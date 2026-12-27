import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6051171644292049518604) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 108864268189756) (lf 1417261) (lf 1417261)) (lf 69825364418591) (lf 3440955)) (node (node (lf 148437156880390) (lf 7231817309306648477710) (lf 148437156880390) (lf 148437156880390)) (node (lf 134153036538020) (lf 8707854091473201627184) (lf 134153036538020) (lf 134153036538020)) (lf 1071984270166999238) (lf 3309935)) (node (node (lf 51129505521677) (lf 7305649328194964455450) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325103) (lf 9445804936808404729936) (lf 12819325103) (lf 12819325103)) (lf 13872528070710125199416) (lf 123159530176596)) (node (node (lf 1008911880453079192) (lf 8191291205416773091360) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1958087) (lf 1157564759124213952) (lf 8117206978352254140424))) (node (node (node (lf 73733) (lf 7305649320498383061004) (lf 73733) (lf 73733)) (node (lf 130304007577741) (lf 120959567364166) (lf 130304007577741) (lf 130304007577741)) (lf 123710025212065) (lf 3227975)) (node (node (lf 10182836931263069306884) (lf 96766553096206) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 8120639513) (lf 129754989428796) (lf 8120639513) (lf 8120639513)) (lf 7449976939) (lf 3391869)) (node (node (lf 121508719730829) (lf 140747824168986) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115691323553) (lf 8707863122861712195676) (lf 106115691323553) (lf 106115691323553)) (lf 17114816699) (lf 126454038577176)) (node (node (lf 125905692598437) (lf 1343524) (lf 125905692598437) (lf 125905692598437)) (lf 1744981) (lf 3195149) (lf 8117306057544056471560))) (node (node (node (lf 4764803079) (lf 140746884644876) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 127558113624156) (lf 131403519221927) (lf 131403519221927)) (lf 1876069) (lf 3473751)) (node (node (lf 31338296188937) (lf 7231970431693979353102) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738222026805) (lf 8191345268403510935620) (lf 35738222026805) (lf 35738222026805)) (lf 15906668716) (lf 1245208)) (node (node (lf 88521357615247) (lf 127553684439066) (lf 88521357615247) (lf 88521357615247)) (lf 178126521409540) (lf 141304224653501) (lf 138550143057966)) (node (node (lf 8486285992611741450374) (lf 8781496945983028166692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122060220809414) (lf 3195163) (lf 8560081958509419560968))) (node (node (node (lf 10268778629) (lf 108861046964236) (lf 10268778629) (lf 10268778629)) (node (lf 97318524526761) (lf 8707746005082144538672) (lf 97318524526761) (lf 97318524526761)) (lf 128108474179749) (lf 3359079)) (node (node (lf 102265185853586) (lf 127552879132686) (lf 102265185853586) (lf 102265185853586)) (node (lf 139101174472885) (lf 130855172161606) (lf 139101174472885) (lf 139101174472885)) (lf 1859795) (lf 136350717116456)) (node (node (lf 53328528777241) (lf 1310752) (lf 53328528777241) (lf 53328528777241)) (lf 14027366537) (lf 2105473) (lf 6051162634893771505672)) (node (node (lf 92919941079177) (lf 130852890460196) (lf 92919941079177) (lf 92919941079177)) (lf 12839492374438441861148) (lf 3326245) (lf 8191246156226359771144)))) (node (node (node (node (lf 286727) (lf 78074720927756) (lf 286727) (lf 286727)) (node (lf 33538393350157) (lf 129754989428796) (lf 33538393350157) (lf 33538393350157)) (lf 53332690051153) (lf 3375425)) (node (node (lf 95668115988614) (lf 6936696425724523053070) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515687) (lf 8781695110963702595632) (lf 1515687) (lf 1515687)) (lf 1908841) (lf 3391859)) (node (node (lf 6241624093) (lf 8707601877799440515098) (lf 6241624093) (lf 6241624093)) (node (lf 17114325167) (lf 130856648556636) (lf 17114325167) (lf 17114325167)) (lf 1153058410180968632) (lf 1835104)) (node (node (lf 11208532131) (lf 127554087092256) (lf 11208532131) (lf 11208532131)) (lf 1958031) (lf 3195139) (lf 84671522357256))) (node (node (node (lf 2483134469) (lf 8781388846397831544844) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 120960238452816) (lf 130304812884109) (lf 130304812884109)) (lf 141302345375905) (lf 3244363)) (node (node (lf 10182981059645553131524) (lf 1163278) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 16711622837) (lf 8707908141265799938108) (lf 16711622837) (lf 16711622837)) (lf 8255299691) (lf 3359103)) (node (node (lf 990895282853224588) (lf 103364428267546) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 141300197728417) (lf 8781713156148537688168) (lf 141300197728417) (lf 141300197728417)) (lf 70926889492573) (lf 7822176178857304195102)) (node (node (lf 8412490009117514285188) (lf 129753378816036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 64327672045637) (lf 3326221) (lf 107761266884616))) (node (node (node (lf 9597689991) (lf 8560081960708442816524) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731410598) (lf 127558247841886) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 59930430971941) (lf 3195229)) (node (node (lf 101165808427158) (lf 107761669537806) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738221977645) (lf 8560289157077627813956) (lf 35738221977645) (lf 35738221977645)) (lf 1957999) (lf 116558702215196)) (node (node (lf 105014166282383) (lf 8707863086577828479002) (lf 105014166282383) (lf 105014166282383)) (lf 125358554259588) (lf 9445872513900345131196) (lf 8412670162993851039802)) (node (node (lf 26940786663433) (lf 8191237164420267802660) (lf 26940786663433) (lf 26940786663433)) (lf 6241869851) (lf 3391773) (lf 103363220307976))) (node (node (node (lf 147336437276676) (lf 120955675049996) (lf 147336437276676) (lf 147336437276676)) (node (lf 864788446912544936) (lf 8781541988576371720240) (lf 864788446912544936) (lf 864788446912544936)) (lf 134705543946405) (lf 3506535)) (node (node (lf 33537319477275) (lf 8191345238716696985614) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808193998979228) (lf 122059750096976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8121131093) (lf 98967723868206)) (node (node (lf 10625756967207516209176) (lf 129753110380576) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 114362498449544) (lf 70927023808609) (lf 7305541231908302716936)) (node (node (lf 128104984289445) (lf 8781641061171104284708) (lf 128104984289445) (lf 128104984289445)) (lf 139103322218653) (lf 3457327) (lf 120955406614536)))) (node (node (node (node (lf 1204357) (lf 6936669403027247153164) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 1605700) (lf 59927477723173) (lf 59927477723173)) (lf 53332689952801) (lf 3178821)) (node (node (lf 14161240211) (lf 90169483231246) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 8560172059089269456956) (lf 1368215) (lf 1368215)) (lf 1621353597059760168) (lf 3252619)) (node (node (lf 103914654638235) (lf 107762474844186) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221944865) (lf 130856782774366) (lf 35738221944865) (lf 35738221944865)) (lf 8523849851) (lf 1867876)) (node (node (lf 55528088969251) (lf 9445723845626832846880) (lf 55528088969251) (lf 55528088969251)) (lf 2752593) (lf 3326211) (lf 8191047997842755108872))) (node (node (node (lf 4630814725) (lf 108861046964236) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 140751448047696) (lf 1433647) (lf 1433647)) (lf 1153045214564843680) (lf 3211601)) (node (node (lf 5838725143) (lf 129751902421006) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 8191291225207982391364) (lf 12416524441) (lf 12416524441)) (lf 68726792478765) (lf 3277185)) (node (node (lf 18144022421519) (lf 8191237158922709663770) (lf 18144022421519) (lf 18144022421519)) (lf 141300197630113) (lf 68726792364093) (lf 7822257249148155150376)) (node (node (lf 3154452519) (lf 7305703376888051138596) (lf 3154452519) (lf 3154452519)) (lf 121510330785989) (lf 3260687) (lf 122054918258696))) (node (node (node (lf 1122313) (lf 8560136003903971360780) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 140753461313646) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 59930162274341) (lf 3342685)) (node (node (lf 32437673631771) (lf 8781532962685419290638) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 8781713136357328388164) (lf 68723570745373) (lf 68723570745373)) (lf 1648386740300070958) (lf 138548935098396)) (node (node (lf 8191210140627843072142) (lf 90170691190816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 179227241013254) (lf 70927023726687) (lf 126456722931776)) (node (node (lf 57727649128485) (lf 8781541981979301953572) (lf 57727649128485) (lf 57727649128485)) (lf 68725718605909) (lf 3211553) (lf 7674728314962298044424))) (node (node (node (lf 94568470126724) (lf 130851279847436) (lf 94568470126724) (lf 94568470126724)) (node (lf 105564995944616) (lf 120958090969136) (lf 105564995944616) (lf 105564995944616)) (lf 1892455) (lf 3441003)) (node (node (lf 6241361947) (lf 8707908115977032499214) (lf 6241361947) (lf 6241361947)) (node (lf 4228341791) (lf 140751448047696) (lf 4228341791) (lf 4228341791)) (lf 16980582645) (lf 1474612)) (node (node (lf 123705863954585) (lf 8117414157129253093408) (lf 123705863954585) (lf 123705863954585)) (lf 127557309071496) (lf 70926889590849) (lf 8781280757807751200776)) (node (node (lf 101716705222793) (lf 114361021104176) (lf 101716705222793) (lf 101716705222793)) (lf 138553499295900) (lf 3309873) (lf 130851011411976)))) (node (node (node (node (lf 1335443) (lf 87970325725196) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 129755526299716) (lf 97318390243469) (lf 97318390243469)) (lf 70925010313249) (lf 3293509)) (node (node (lf 3557007385) (lf 90169483231246) (lf 3557007385) (lf 3557007385)) (node (lf 4362543129) (lf 8560181066288524214332) (lf 4362543129) (lf 4362543129)) (lf 136904835899561) (lf 3449251)) (node (node (lf 121508719730843) (lf 122056126218266) (lf 121508719730843) (lf 121508719730843)) (node (lf 70922862469153) (lf 140753058660456) (lf 70922862469153) (lf 70922862469153)) (lf 8523833403) (lf 2064508)) (node (node (lf 88255274378863047984037892) (lf 103365099356196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5839167571) (lf 3227913) (lf 90169080578056))) (node (node (node (lf 11074117765) (lf 122055186694156) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1933420) (lf 61026049777679) (lf 61026049777679)) (lf 6913024035) (lf 3342673)) (node (node (lf 1677910025) (lf 96766553096206) (lf 1677910025) (lf 1677910025)) (node (lf 11585104751533025091610) (lf 127556503011396) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 13429788191944845590572) (lf 98966247473176)) (node (node (lf 52228882882575) (lf 8191291202118238208026) (lf 52228882882575) (lf 52228882882575)) (lf 9445602264933595480224) (lf 141304224768221) (lf 126455380754476)) (node (node (lf 11745435815) (lf 8781442902787499622436) (lf 11745435815) (lf 11745435815)) (lf 134154714497220) (lf 3195157) (lf 140746616209416))) (node (node (node (lf 9740061028098481635332) (lf 8117450174931155845132) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369121227842879528) (lf 107763951239216) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 130307766132933) (lf 3514795)) (node (node (lf 102815008792731) (lf 8191291195521168441358) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472891) (lf 120959567364166) (lf 139101174472891) (lf 139101174472891)) (lf 2056437) (lf 136350046027806)) (node (node (lf 35736342749213) (lf 8560027928508030550048) (lf 35736342749213) (lf 35736342749213)) (lf 15638077639) (lf 1153061709118554302) (lf 138553498501216)) (node (node (lf 31339370061833) (lf 120957285662756) (lf 31339370061833) (lf 31339370061833)) (lf 68725987057693) (lf 3522851) (lf 8707745983091911983112))) (node (node (node (lf 94568470126724) (lf 8560289126291302236172) (lf 94568470126724) (lf 94568470126724)) (node (lf 103366442524836) (lf 130853695766576) (lf 103366442524836) (lf 103366442524836)) (lf 13208364209916567371814) (lf 3309933)) (node (node (lf 2214830093) (lf 87971265249306) (lf 2214830093) (lf 2214830093)) (node (lf 12953575611) (lf 8560289163674697580624) (lf 12953575611) (lf 12953575611)) (lf 16980549845) (lf 123158187999296)) (node (node (lf 864779649745649816) (lf 8707745996286051516448) (lf 864779649745649816) (lf 864779649745649816)) (lf 1827025) (lf 141304358969569) (lf 6493893499862860808200)) (node (node (lf 8560081976655523119240) (lf 127555160834096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 53332690034719) (lf 3473719) (lf 8781650052977196253192))))) (node (node (node (node (node (lf 155653) (lf 78074720927756) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 1540156) (lf 33538393350181) (lf 33538393350181)) (lf 12913288357932669026390) (lf 3522875)) (node (node (lf 148437157003279) (lf 84671925010446) (lf 148437157003279) (lf 148437157003279)) (node (lf 516153) (lf 8781641067768174051376) (lf 516153) (lf 516153)) (lf 1071984270166999206) (lf 3342703)) (node (node (lf 51131384602653) (lf 90170288537626) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325087) (lf 122060555403356) (lf 12819325087) (lf 12819325087)) (lf 1693423836756607032) (lf 125358553464916)) (node (node (lf 1008911880453062808) (lf 9445669802431304302624) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1630351) (lf 1157564758855778496) (lf 8190993954647226564616))) (node (node (node (lf 2483101701) (lf 90169349013516) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 129755660517446) (lf 103915460010125) (lf 103915460010125)) (lf 141302345474257) (lf 3293511)) (node (node (lf 10182981046451145162756) (lf 103363622961166) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12953526453) (lf 130854501072956) (lf 12953526453) (lf 12953526453)) (lf 7315742819) (lf 3416479)) (node (node (lf 846764701413228684) (lf 7231916395095520575514) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744801) (lf 9445732885811436437596) (lf 141300197744801) (lf 141300197744801)) (lf 2072701) (lf 95667980976156)) (node (node (lf 125906229469349) (lf 120957285662756) (lf 125906229469349) (lf 125906229469349)) (lf 51132995625029) (lf 3244301) (lf 8707601867903835865096))) (node (node (node (lf 1543626759) (lf 7231916387398939181068) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 129757136912476) (lf 105015240155279) (lf 105015240155279)) (lf 59930162520133) (lf 3490135)) (node (node (lf 88520954929289) (lf 103363622961166) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064504349) (lf 8560280149878373056580) (lf 33539064504349) (lf 33539064504349)) (lf 16913375404) (lf 94568469331996)) (node (node (lf 105014166282395) (lf 129752707727386) (lf 105014166282395) (lf 105014166282395)) (lf 178127595151364) (lf 141304224522429) (lf 139649654702126)) (node (node (lf 1384489) (lf 7674728330355460833316) (lf 1384489) (lf 1384489)) (lf 6376104027) (lf 3244315) (lf 8707655911099364409352))) (node (node (node (lf 11342651529) (lf 8781541968785162420236) (lf 11342651529) (lf 11342651529)) (node (lf 106114751783085) (lf 8781532981377116962864) (lf 106114751783085) (lf 106114751783085)) (lf 134706081079493) (lf 3408231)) (node (node (lf 1286173) (lf 129751902421006) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 140750776959046) (lf 139101174472861) (lf 139101174472861)) (lf 137455329886418) (lf 102266124582956)) (node (node (lf 10625612834976808796184) (lf 120957017227296) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 15637979273) (lf 70927023841401) (lf 76974940848136)) (node (node (lf 97318121824393) (lf 140748495257636) (lf 97318121824393) (lf 97318121824393)) (lf 12839492372788973043740) (lf 3375401) (lf 8560181037701221892104)))) (node (node (node (node (lf 286739) (lf 8190993956846249820172) (lf 286739) (lf 286739)) (node (lf 59927477755949) (lf 130854501072956) (lf 59927477755949) (lf 59927477755949)) (lf 70925010329693) (lf 3408193)) (node (node (lf 1204243) (lf 7231844330904412749838) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 7305793462074738245692) (lf 1515671) (lf 1515671)) (lf 66527500755045) (lf 3424627)) (node (node (lf 51131384569869) (lf 8781388854094412939290) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 140752253354076) (lf 1581121) (lf 1581121)) (lf 140754200461496) (lf 136354475212896)) (node (node (lf 15235063971) (lf 129753110380576) (lf 15235063971) (lf 15235063971)) (lf 1712209) (lf 3227907) (lf 6493947543058389352456))) (node (node (node (lf 4630618117) (lf 96766418878476) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 122059750096976) (lf 846773498580074636) (lf 846773498580074636)) (lf 1153045214564942032) (lf 3260747)) (node (node (lf 10182981059645553180676) (lf 120955809267726) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12953526441) (lf 8781695117560772362300) (lf 12953526441) (lf 12953526441)) (lf 13355992209000642732130) (lf 3383707)) (node (node (lf 1302559) (lf 8117414153830718210074) (lf 1302559) (lf 1302559)) (lf 106115288670369) (lf 70926889492541) (lf 8265006123018195828766)) (node (node (lf 8412526037914533249156) (lf 130852890460196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6241820741) (lf 3162383) (lf 114358336749576))) (node (node (node (lf 10134560903) (lf 7231970430594467725324) (lf 10134560903) (lf 10134560903)) (node (lf 1071953480082833550) (lf 129757942218856) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 64328477483045) (lf 3244381)) (node (node (lf 101165338640520) (lf 8191237152325639897102) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311925) (lf 8781650085962545086532) (lf 68723839311925) (lf 68723839311925)) (lf 61030076833839) (lf 123155772080156)) (node (node (lf 8191075032088930599054) (lf 9445732849527552720922) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1630279) (lf 9445872513899808129212) (lf 9150539925943575281722)) (node (node (lf 57727112241161) (lf 8781532974780047196196) (lf 57727112241161) (lf 57727112241161)) (lf 6376087579) (lf 3440927) (lf 8117414143935113560072))) (node (node (node (lf 147337511018500) (lf 122055186694156) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318457409704) (lf 114361021104176) (lf 97318457409704) (lf 97318457409704)) (lf 8707908163813707907236) (lf 3539303)) (node (node (lf 51129505521691) (lf 8560280120191559106574) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592315) (lf 127557308317776) (lf 4362592315) (lf 4362592315)) (lf 8389566549) (lf 116559910174766)) (node (node (lf 88521357631641) (lf 140748226822176) (lf 88521357631641) (lf 88521357631641)) (lf 1044949476048404616) (lf 70927023808577) (lf 76974940848136)) (node (node (lf 101716168319113) (lf 9445732855025110859812) (lf 101716168319113) (lf 101716168319113)) (lf 139103053717661) (lf 3506479) (lf 122054918258696)))) (node (node (node (node (lf 1335429) (lf 8117261023746805940236) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 120959433146436) (lf 59926403915789) (lf 59926403915789)) (lf 70925010329633) (lf 3195205)) (node (node (lf 115459056910483) (lf 6493992582353198022670) (lf 115459056910483) (lf 115459056910483)) (node (lf 104465954029718) (lf 8781532987974186729532) (lf 104465954029718) (lf 104465954029718)) (lf 1621361843598311464) (lf 3375481)) (node (node (lf 121506840682651) (lf 114359544709146) (lf 121506840682651) (lf 121506840682651)) (node (lf 70922862567473) (lf 140752387571806) (lf 70922862567473) (lf 70922862567473)) (lf 8389615723) (lf 1884262)) (node (node (lf 55528357437477) (lf 9445732852826087604256) (lf 55528357437477) (lf 55528357437477)) (lf 22549364817) (lf 3383707) (lf 8781343808202534502408))) (node (node (node (lf 9463472261) (lf 114358605185036) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 1802332) (lf 26941189316623) (lf 26941189316623)) (lf 6913040483) (lf 3244369)) (node (node (lf 10671562903) (lf 130851414065166) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 8560226106682844512324) (lf 16711622825) (lf 16711622825)) (lf 1639378441399517284) (lf 3309953)) (node (node (lf 34636831121423) (lf 8707745992987516633114) (lf 34636831121423) (lf 34636831121423)) (lf 7121298999747529801888) (lf 114852675792889672658419772) (lf 125355600674856)) (node (node (lf 6912548903) (lf 7674638258362913259556) (lf 6912548903) (lf 6912548903)) (lf 134705007206597) (lf 3293455) (lf 127552476479496))) (node (node (node (lf 9740061028098481635332) (lf 7305793435686459179020) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450033) (lf 7231970450385677025328) (lf 1450033) (lf 1450033)) (lf 107598678076773038304280612) (lf 3162463)) (node (node (lf 10404368998033204142098) (lf 108861181181966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 95509714830349899516968988) (lf 9445804930211334963268) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 139654017630382) (lf 92369580261406)) (node (node (lf 8191210140077751713934) (lf 7231862355198526914592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14027382981) (lf 14093889002893577404478) (lf 139650862661696)) (node (node (lf 31338833158153) (lf 114360215797796) (lf 31338833158153) (lf 31338833158153)) (lf 51133398294557) (lf 3277089) (lf 107761266884616))) (node (node (node (lf 10470137988) (lf 140746884644876) (lf 10470137988) (lf 10470137988)) (node (lf 1482805) (lf 122057602613296) (lf 1482805) (lf 1482805)) (lf 57731273482311) (lf 3178861)) (node (node (lf 33537051025421) (lf 8781695092272004923406) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 8191345275000580702288) (lf 8523341883) (lf 8523341883)) (lf 16712114405) (lf 116560715481146)) (node (node (lf 106113677893785) (lf 107762877497376) (lf 106113677893785) (lf 106113677893785)) (lf 876635) (lf 70926889394241) (lf 5682236760618164142088)) (node (node (lf 128104984289417) (lf 1441840) (lf 128104984289417) (lf 128104984289417)) (lf 138553297895580) (lf 3326257) (lf 8191345235418162102280)))) (node (node (node (node (lf 89070240841860) (lf 90169349013516) (lf 89070240841860) (lf 89070240841860)) (node (lf 130304007577765) (lf 130855037943876) (lf 130304007577765) (lf 130304007577765)) (lf 70925010214945) (lf 3342661)) (node (node (lf 5704491033) (lf 8117306060842591354894) (lf 5704491033) (lf 5704491033)) (node (lf 8120705081) (lf 114361826410556) (lf 8120705081) (lf 8120705081)) (lf 15638241449) (lf 3187075)) (node (node (lf 103914654638221) (lf 127553684439066) (lf 103914654638221) (lf 103914654638221)) (node (lf 96716463925156082222497824) (lf 130857722298476) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8255266875) (lf 2080894)) (node (node (lf 88255274414891845003001860) (lf 107763145932836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6107603027) (lf 3293449) (lf 6936714436824497684488))) (node (node (node (lf 13221601413) (lf 127552744914956) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585039) (lf 1949806) (lf 61027123585039) (lf 61027123585039)) (lf 15504023779) (lf 3359063)) (node (node (lf 2214797321) (lf 8117360104038119899150) (lf 2214797321) (lf 2214797321)) (node (lf 105016045559963) (lf 129755526299716) (lf 105016045559963) (lf 105016045559963)) (lf 1639378441399468076) (lf 116558433779736)) (node (node (lf 52231030431759) (lf 8560226083593100328986) (lf 52231030431759) (lf 52231030431759)) (lf 9445602263833815416992) (lf 139105067180253) (lf 139649520484396)) (node (node (lf 15503532199) (lf 7231970443788607258660) (lf 15503532199) (lf 15503532199)) (lf 134155184283844) (lf 3227925) (lf 7231916385199915925512))) (node (node (node (lf 1188972293469052934) (lf 8191237151226128269324) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369129474381430828) (lf 8117450194722365145136) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 130307766132901) (lf 3375461)) (node (node (lf 86871888846994) (lf 9445669792535699652622) (lf 86871888846994) (lf 86871888846994)) (node (lf 139100906021037) (lf 122059079008326) (lf 139100906021037) (lf 139100906021037)) (lf 2007267) (lf 138549069316126)) (node (node (lf 53328528793629) (lf 8707601881097975398432) (lf 53328528793629) (lf 53328528793629)) (lf 14027382921) (lf 1153061709118423230) (lf 139653010145376)) (node (node (lf 57727649128457) (lf 122056797306916) (lf 57727649128457) (lf 57727649128457)) (lf 68725718556701) (lf 3195173) (lf 8781532959386884407304))) (node (node (node (lf 1171471) (lf 6051225688587089690638) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 140749300564016) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 13208337187768711561254) (lf 3342701)) (node (node (lf 4093911069) (lf 90170288537626) (lf 4093911069) (lf 4093911069)) (node (lf 12953575599) (lf 8781650092559614853200) (lf 12953575599) (lf 12953575599)) (lf 16980549813) (lf 1572928)) (node (node (lf 1008894837821505688) (lf 108862389141536) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1958097) (lf 141304358969537) (lf 6936615357632695353352)) (node (node (lf 8560118005452542083208) (lf 129754184122416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 53332690001951) (lf 3522871) (lf 9445732839631948070920))))) (node (node (node (node (node (lf 286725) (lf 7231763265011608305676) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 120958896275516) (lf 26941055082509) (lf 26941055082509)) (lf 12913288357932669026334) (lf 3309885)) (node (node (lf 1215997190170861574) (lf 8559982882616152113166) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1396149973103722518) (lf 8560289146082511536176) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1071984270166769830) (lf 3482023)) (node (node (lf 4093878285) (lf 8117306067439661121562) (lf 4093878285) (lf 4093878285)) (node (lf 17114325179) (lf 127558113624156) (lf 17114325179) (lf 17114325179)) (lf 141303956185273) (lf 1736788)) (node (node (lf 1335331) (lf 120957017227296) (lf 1335331) (lf 1335331)) (lf 1958111) (lf 1157563659344150720) (lf 8707502788712033533960))) (node (node (node (lf 4630585349) (lf 8117306059743079727116) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 130855172161606) (lf 130304812884133) (lf 130304812884133)) (lf 123709890896033) (lf 3162443)) (node (node (lf 10182981059645553180690) (lf 107761669537806) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12416622761) (lf 140750105870396) (lf 12416622761) (lf 12416622761)) (lf 8255283307) (lf 3441021)) (node (node (lf 990895282853224602) (lf 96767358402586) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557105825) (lf 8707908158857985982556) (lf 106115557105825) (lf 106115557105825)) (lf 68727732019293) (lf 139648446742556)) (node (node (lf 6641602578041397330052) (lf 122056797306916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6241820755) (lf 3260685) (lf 96766150443016))) (node (node (node (lf 2617368583) (lf 7305703363693911605260) (lf 2617368583) (lf 2617368583)) (node (lf 131404458762415) (lf 130856648556636) (lf 131404458762415) (lf 131404458762415)) (lf 55531981545509) (lf 3539287)) (node (node (lf 101715631349897) (lf 8560136005003482988558) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570860085) (lf 8707854102468317904964) (lf 68723570860085) (lf 68723570860085)) (lf 138554371768492) (lf 95667980976156)) (node (node (lf 122606352326811) (lf 130852219371546) (lf 122606352326811) (lf 122606352326811)) (lf 1459221260487139332) (lf 139104664527069) (lf 126455917625396)) (node (node (lf 26940786663461) (lf 107763145932836) (lf 26940786663461) (lf 26940786663461)) (lf 6241869907) (lf 3277083) (lf 8781442887394336833544))) (node (node (node (lf 756688309476966532) (lf 114358605185036) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783081) (lf 108863462883376) (lf 106114751783081) (lf 106114751783081)) (lf 134706081079461) (lf 3424615)) (node (node (lf 2214830107) (lf 130851414065166) (lf 2214830107) (lf 2214830107)) (node (lf 139100905971869) (lf 8707908146763358076998) (lf 139100905971869) (lf 139100905971869)) (lf 2007157) (lf 126455380754476)) (node (node (lf 10625756950164884652056) (lf 122056528871456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15638077577) (lf 70927023841377) (lf 6493884492663606050824)) (node (node (lf 128104447402121) (lf 8191345250811324891172) (lf 128104447402121) (lf 128104447402121)) (lf 12839492374438441811996) (lf 3408169) (lf 8191291192222633558024)))) (node (node (node (node (lf 1161947396767268868) (lf 8559928838321111941132) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 59926672416781) (lf 108864805060676) (lf 59926672416781) (lf 59926672416781)) (lf 53332690051105) (lf 3440961)) (node (node (lf 221203) (lf 87970459942926) (lf 221203) (lf 221203)) (node (lf 1564839) (lf 107764756545596) (lf 1564839) (lf 1564839)) (lf 57731273498665) (lf 3473779)) (node (node (lf 85837127663781805736280076) (lf 96767358402586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738356162593) (lf 127558247841886) (lf 35738356162593) (lf 35738356162593)) (lf 136905574121656) (lf 138553498501216)) (node (node (lf 1351717) (lf 130852622024736) (lf 1351717) (lf 1351717)) (lf 22549364817) (lf 3252619) (lf 7231817306008113594376))) (node (node (node (lf 303109) (lf 103363488743436) (lf 303109) (lf 303109)) (node (lf 1062952877965025444) (lf 127557308317776) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1013431976714698912) (lf 3342667)) (node (node (lf 2080579607) (lf 122055320911886) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 108864805060676) (lf 12953526425) (lf 12953526425)) (lf 1941613) (lf 3441023)) (node (node (lf 18144022454287) (lf 8781496940485470027802) (lf 18144022454287) (lf 18144022454287)) (lf 141300197695665) (lf 70926889361469) (lf 9150539910550412492830)) (node (node (lf 8412526040113757855876) (lf 140748495257636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7852499029) (lf 3211535) (lf 1114120))) (node (node (node (lf 11208302727) (lf 7305757406889440149516) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410574) (lf 130857453863016) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 57731139018789) (lf 3277149)) (node (node (lf 101165808427144) (lf 8560172033800502018062) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738221912093) (lf 8707908145663846449220) (lf 35738221912093) (lf 35738221912093)) (lf 1648378493627318318) (lf 125354795368476)) (node (node (lf 8191210140627843104918) (lf 8707908122574102265882) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 179227241136199) (lf 9445872510601273245884) (lf 139650460008506)) (node (node (lf 31339370061861) (lf 108862657576996) (lf 31339370061861) (lf 31339370061861)) (lf 6107586587) (lf 3490079) (lf 8560136001704948105224))) (node (node (node (lf 147337511141389) (lf 127552744914956) (lf 147337511141389) (lf 147337511141389)) (node (lf 105564995961004) (lf 8560226095687728234544) (lf 105564995961004) (lf 105564995961004)) (lf 9003056068993060733092) (lf 3228009)) (node (node (lf 1946378253) (lf 8781641049076476379150) (lf 1946378253) (lf 1946378253)) (node (lf 4362592287) (lf 129756331606096) (lf 4362592287) (lf 4362592287)) (lf 8389566517) (lf 1425454)) (node (node (lf 106113677910173) (lf 96767761055776) (lf 106113677910173) (lf 106113677910173)) (lf 127556637982856) (lf 70927023611969) (lf 8559919828922833928200)) (node (node (lf 128105521160357) (lf 103365904662576) (lf 128105521160357) (lf 128105521160357)) (lf 138553499295956) (lf 3178801) (lf 127552476479496)))) (node (node (node (node (lf 1204359) (lf 8191048000041778364428) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 122058944790596) (lf 59927477723149) (lf 59927477723149)) (lf 70925010313297) (lf 3227973)) (node (node (lf 1946361875) (lf 7231862345302922264590) (lf 1946361875) (lf 1946361875)) (node (lf 4362543157) (lf 108864268189756) (lf 4362543157) (lf 4362543157)) (lf 1621361843598295080) (lf 3408249)) (node (node (lf 103914386186381) (lf 1261594) (lf 103914386186381) (lf 103914386186381)) (node (lf 70922862567457) (lf 129757942218856) (lf 70922862567457) (lf 70922862567457)) (lf 8389615675) (lf 136354877866086)) (node (node (lf 88253503491431971867082756) (lf 8707908125872637149216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 22549364817) (lf 3178761) (lf 87970057289736))) (node (node (node (lf 11074084997) (lf 1146892) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994319) (lf 1818718) (lf 34637904994319) (lf 34637904994319)) (lf 6778806307) (lf 3260753)) (node (node (lf 7895918115861830975622) (lf 140747018862606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 120959433146436) (lf 16711622809) (lf 16711622809)) (lf 1639370194860933164) (lf 85772107743256)) (node (node (lf 52229017165839) (lf 8781532969282489057306) (lf 52229017165839) (lf 52229017165839)) (lf 9445602264933595545776) (lf 114852675792889672658288700) (lf 126455112319016)) (node (node (lf 6912532515) (lf 96768029491236) (lf 6912532515) (lf 6912532515)) (lf 120960574963908) (lf 3326223) (lf 129751499767816))) (node (node (node (lf 1188963496369373188) (lf 7674728317161321299980) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 103365904662576) (lf 35737416622121) (lf 35737416622121)) (lf 128108474425509) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 8117459183229922230286) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 114362497499206) (lf 106115557187765) (lf 106115557187765)) (lf 811091) (lf 94568603549726)) (node (node (lf 1318945) (lf 90170691190816) (lf 1318945) (lf 1318945)) (lf 15637995717) (lf 14093889002893577273406) (lf 139652204838996)) (node (node (lf 57728185999397) (lf 8191291207615796346916) (lf 57728185999397) (lf 57728185999397)) (lf 68725987057749) (lf 3326241) (lf 8117450172732132589576))) (node (node (node (lf 11543879812) (lf 8560280119092047478796) (lf 11543879812) (lf 11543879812)) (node (lf 3825639461) (lf 127555160834096) (lf 3825639461) (lf 3825639461)) (lf 61029942616135) (lf 3195245)) (node (node (lf 51129237069837) (lf 87971265249306) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 8560280156475442823248) (lf 4228243487) (lf 4228243487)) (lf 16712114389) (lf 123157785346106)) (node (node (lf 123708011454621) (lf 8191237162221244547104) (lf 123708011454621) (lf 123708011454621)) (lf 22146793562) (lf 14167680482238421467232) (lf 6051171642093026263048)) (node (node (lf 128105521160329) (lf 120958090969136) (lf 128105521160329) (lf 128105521160329)) (lf 1135030266232471708) (lf 3359031) (lf 8781641045777941495816)))) (node (node (node (node (lf 1089541) (lf 6936714439023520940044) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 140750642741316) (lf 103915728511117) (lf 103915728511117)) (lf 12987084341976450695200) (lf 3162439)) (node (node (lf 5704687641) (lf 8560027918612425900046) (lf 5704687641) (lf 5704687641)) (node (lf 3825541145) (lf 122058407919676) (lf 3825541145) (lf 3825541145)) (lf 16712016041) (lf 3219847)) (node (node (lf 121506840682637) (lf 129752707727386) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 140753461313646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17114833147) (lf 6641530511643681980440)) (node (node (lf 88255274414894044227608580) (lf 108862657576996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6107619411) (lf 3326217) (lf 7231862342004387381256))) (node (node (node (lf 13221798021) (lf 129751768203276) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567662002214) (lf 2097280) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 15504007331) (lf 3408215)) (node (node (lf 3825475609) (lf 8191147080333092323342) (lf 3825475609) (lf 3825475609)) (node (lf 137451705696443) (lf 130855037943876) (lf 137451705696443) (lf 137451705696443)) (lf 139104127590573) (lf 123155503644696)) (node (node (lf 86441664369572614550798358) (lf 120956614574106) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1613893) (lf 141304224719069) (lf 105564793733166)) (node (node (lf 11745419427) (lf 103365099356196) (lf 11745419427) (lf 11745419427)) (lf 1540282755446358038) (lf 3277077) (lf 96766150443016))) (node (node (node (lf 1188972293469052932) (lf 8560172032700990390284) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1369129474381430824) (lf 8191237171017337569328) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 134705812644037) (lf 3391845)) (node (node (lf 102265185861787) (lf 120955809267726) (lf 102265185861787) (lf 102265185861787)) (node (lf 106115557138605) (lf 127556637229126) (lf 106115557138605) (lf 106115557138605)) (lf 2007251) (lf 95668786282536)) (node (node (lf 53328528793625) (lf 103364830920736) (lf 53328528793625) (lf 53328528793625)) (lf 15637995657) (lf 1153061708313116862) (lf 139654889193596)) (node (node (lf 57728185999369) (lf 127554355527716) (lf 57728185999369) (lf 57728185999369)) (lf 12839492374438441861204) (lf 3227941) (lf 108860778528776))) (node (node (node (lf 1215997190170861574) (lf 84671925010446) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134153036562613) (lf 8191345257408394657840) (lf 134153036562613) (lf 134153036562613)) (lf 128108608643271) (lf 3162479)) (node (node (lf 6241394717) (lf 6936714446720102334490) (lf 6241394717) (lf 6241394717)) (node (lf 12953575583) (lf 9445732879214366670928) (lf 12953575583) (lf 12953575583)) (lf 16443547829) (lf 136352327729216)) (node (node (lf 8265006124671624773784) (lf 114359947362336) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1712271) (lf 141304224751809) (lf 7231763262812585050120)) (node (node (lf 8560118009301034123400) (lf 130853695766576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69825498701855) (lf 3359035) (lf 8707908112678497615880))))) (node (node (node (node (node (lf 155655) (lf 7305550241306580729868) (lf 155655) (lf 155655)) (node (lf 59926672416805) (lf 127555966140476) (lf 59926672416805) (lf 59926672416805)) (lf 1843297) (lf 3350935)) (node (node (lf 11745353871) (lf 6051252710184853962766) (lf 11745353871) (lf 11745353871)) (node (lf 1564857) (lf 8707908134668730171440) (lf 1564857) (lf 1564857)) (lf 1071983720075411622) (lf 3359091)) (node (node (lf 6241361933) (lf 8191093043734633545754) (lf 6241361933) (lf 6241361933)) (node (lf 12819226783) (lf 129757136912476) (lf 12819226783) (lf 12819226783)) (lf 140754200461544) (lf 138552693194836)) (node (node (lf 1306097770557636643) (lf 122056528871456) (lf 1306097770557636643) (lf 1306097770557636643)) (lf 1826959) (lf 3162371) (lf 6051225685288554807304))) (node (node (node (lf 106501) (lf 8191093036038052151308) (lf 106501) (lf 106501)) (node (lf 130303739076749) (lf 1704016) (lf 130303739076749) (lf 130303739076749)) (lf 141302345474209) (lf 3195211)) (node (node (lf 10182981059645284696068) (lf 114358739402766) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 12416622745) (lf 8781641074365243818044) (lf 12416622745) (lf 12416622745)) (lf 7449960547) (lf 3539325)) (node (node (lf 990895282651873420) (lf 7231970438291049119770) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728433) (lf 8781713149551467921500) (lf 141300197728433) (lf 141300197728433)) (lf 68727732019261) (lf 9372062967922403770396)) (node (node (lf 8412526040113757855906) (lf 127554355527716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5704933445) (lf 3293453) (lf 103363220307976))) (node (node (node (lf 4764852231) (lf 96766418878476) (lf 4764852231) (lf 4764852231)) (node (lf 855780697969049742) (lf 140752253354076) (lf 855780697969049742) (lf 855780697969049742)) (lf 59930430971973) (lf 3178845)) (node (node (lf 87971199107208) (lf 8781496933888400261134) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570860061) (lf 8781641078763290329156) (lf 68723570860061) (lf 68723570860061)) (lf 138554371768492) (lf 98966515908636)) (node (node (lf 88521357582479) (lf 8781641055673546145818) (lf 88521357582479) (lf 88521357582479)) (lf 15369674949) (lf 139104127525053) (lf 139650057355316)) (node (node (lf 22542605918217) (lf 8117450188125295378468) (lf 22542605918217) (lf 22542605918217)) (lf 8255152219) (lf 3326235) (lf 7231970428395444469768))) (node (node (node (lf 1155085) (lf 8560226075896518934540) (lf 1155085) (lf 1155085)) (node (lf 864788446912544936) (lf 8117459201921619902512) (lf 864788446912544936) (lf 864788446912544936)) (lf 130307497435301) (lf 3457383)) (node (node (lf 18143888236557) (lf 140747018862606) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401632412) (lf 120960238452816) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8389599349) (lf 1409068)) (node (node (lf 10625756967207516225564) (lf 127554087092256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 127557309087940) (lf 70927023841345) (lf 7231754255613330292744)) (node (node (lf 97318121808009) (lf 8707854084876131860516) (lf 97318121808009) (lf 97318121808009)) (lf 139103322218709) (lf 3440943) (lf 8560226073697495678984)))) (node (node (node (node (lf 1106053) (lf 9445372553860781031436) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 114362363281476) (lf 33538124849165) (lf 33538124849165)) (lf 70925010329681) (lf 3547567)) (node (node (lf 10403111059) (lf 8560009904213916385294) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 8117450201319434911804) (lf 1564823) (lf 1564823)) (lf 66527500738601) (lf 3539315)) (node (node (lf 88521223397517) (lf 103364428267546) (lf 88521223397517) (lf 88521223397517)) (node (lf 70922862583857) (lf 129757271130206) (lf 70922862583857) (lf 70922862583857)) (lf 140754200363192) (lf 139653010145376)) (node (node (lf 24741763391523) (lf 8191345248612301635616) (lf 24741763391523) (lf 24741763391523)) (lf 22549364817) (lf 3318163) (lf 84671522357256))) (node (node (node (lf 565253) (lf 107761535320076) (lf 565253) (lf 565253)) (node (lf 1062952877965025420) (lf 129756331606096) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 9445746397716005126304) (lf 3178833)) (node (node (lf 5838675991) (lf 127552879132686) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 8117504248913009967172) (lf 16711688377) (lf 16711688377)) (lf 59930565189677) (lf 3539327)) (node (node (lf 52229017165851) (lf 107762474844186) (lf 52229017165851) (lf 52229017165851)) (lf 141300197695649) (lf 68727329366109) (lf 126454441230366)) (node (node (lf 2751782947) (lf 7231916400593078714404) (lf 2751782947) (lf 2751782947)) (lf 7852433477) (lf 3244303) (lf 120955406614536))) (node (node (node (lf 13355786375) (lf 8117414146134136815628) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 130857722298476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 64328745918533) (lf 3293533)) (node (node (lf 1269787) (lf 8707745986390446866446) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 8781695121958818873412) (lf 68723839311917) (lf 68723839311917)) (lf 1648386740300103726) (lf 1277980)) (node (node (lf 8191210140627843104910) (lf 8781713113267584204826) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 179226167271430) (lf 2089087) (lf 123158187999296)) (node (node (lf 26940786647049) (lf 8560181053094384680996) (lf 26940786647049) (lf 26940786647049)) (lf 1810525) (lf 3178785) (lf 8781496930589865377800))) (node (node (node (lf 1206988891270258692) (lf 129751768203276) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105564995961000) (lf 8707800048277673082928) (lf 105564995961000) (lf 105564995961000)) (lf 9003074085041038983332) (lf 3309929)) (node (node (lf 4093878299) (lf 9445732842930482954254) (lf 4093878299) (lf 4093878299)) (node (lf 8523358271) (lf 130855843250256) (lf 8523358271) (lf 8523358271)) (lf 7852564565) (lf 116560312827956)) (node (node (lf 106113677910169) (lf 103364830920736) (lf 106113677910169) (lf 106113677910169)) (lf 127557309087880) (lf 70926889590881) (lf 8707493781512778776584)) (node (node (lf 128104447385737) (lf 107763951239216) (lf 128104447385737) (lf 128104447385737)) (lf 123160135106716) (lf 3211569) (lf 129751499767816)))) (node (node (node (node (lf 1335431) (lf 87970325725196) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 127556503011396) (lf 103915728511141) (lf 103915728511141)) (lf 53332555735073) (lf 3260741)) (node (node (lf 5704458259) (lf 7305649321597894688782) (lf 5704458259) (lf 5704458259)) (node (lf 4362543145) (lf 8117459208518689669180) (lf 4362543145) (lf 4362543145)) (lf 16712016101) (lf 3424633)) (node (node (lf 121506572230797) (lf 120956614574106) (lf 121506572230797) (lf 121506572230797)) (node (lf 35737953509409) (lf 130857453863016) (lf 35737953509409) (lf 35737953509409)) (lf 8523833435) (lf 2031736)) (node (node (lf 88255274414894044227608610) (lf 96768029491236) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1843409) (lf 3211529) (lf 87970057289736))) (node (node (node (lf 13221568645) (lf 120955675049996) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 1900648) (lf 61026184060943) (lf 61026184060943)) (lf 7181492323) (lf 3293521)) (node (node (lf 1253401) (lf 7231916388498450808846) (lf 1253401) (lf 1253401)) (node (lf 1414197357364871227) (lf 122058944790596) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1639378441399517228) (lf 95667712540696)) (node (node (lf 52228882915343) (lf 108861986488346) (lf 52228882915343) (lf 52228882915343)) (lf 9445602264933595545760) (lf 141304224768237) (lf 123156845821996)) (node (node (lf 6912598055) (lf 8117360116132747804708) (lf 6912598055) (lf 6912598055)) (lf 134155184283858) (lf 3178773) (lf 130851011411976))) (node (node (node (lf 1188972292462395396) (lf 107761535320076) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11215908654132681343016) (lf 7674728336952530599984) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 134706081112293) (lf 3375457)) (node (node (lf 10404369013426366930962) (lf 114358739402766) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187757) (lf 8191291226307494019142) (lf 106115557187757) (lf 106115557187757)) (lf 1666398940121808978) (lf 1294366)) (node (node (lf 18144022470681) (lf 8117306070738196004896) (lf 18144022470681) (lf 18144022470681)) (lf 13356277897) (lf 1153061709118554334) (lf 136354475212896)) (node (node (lf 57727112224777) (lf 8560226089090658467876) (lf 57727112224777) (lf 57727112224777)) (lf 53332555767837) (lf 3457315) (lf 8191237149027105013768))) (node (node (node (lf 11544002701) (lf 8707854071681992327180) (lf 11544002701) (lf 11544002701)) (node (lf 4094074917) (lf 129754184122416) (lf 4094074917) (lf 4094074917)) (lf 57731273252903) (lf 3244397)) (node (node (lf 51131384569883) (lf 7231844337501482516506) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341855) (lf 9445723872015111913552) (lf 8523341855) (lf 8523341855)) (lf 16712114357) (lf 1523770)) (node (node (lf 123708011454617) (lf 8560172043696106668064) (lf 123708011454617) (lf 123708011454617)) (lf 1712327) (lf 14167680482238421270592) (lf 78074452492296)) (node (node (lf 6789194545579406164104) (lf 122057602613296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1826911) (lf 3424567) (lf 9445723832432693313544)))) (node (node (node (node (lf 872488965) (lf 7231862344203410636812) (lf 872488965) (lf 872488965)) (node (lf 130304812916909) (lf 1622086) (lf 130304812916909) (lf 130304812916909)) (lf 141302345490653) (lf 3211591)) (node (node (lf 5704687645) (lf 8707601871202370748430) (lf 5704687645) (lf 5704687645)) (node (lf 8120639529) (lf 127555966140476) (lf 8120639529) (lf 8120639529)) (lf 1117020816129425576) (lf 3375485)) (node (node (lf 121508719763613) (lf 130852219371546) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115691421857) (lf 8560289170271767347292) (lf 106115691421857) (lf 106115691421857)) (lf 16980598971) (lf 7822203197156533583896)) (node (node (lf 99517413499043) (lf 114360215797796) (lf 99517413499043) (lf 99517413499043)) (lf 14295916691) (lf 3178765) (lf 90169080578056))) (node (node (node (lf 1006706695) (lf 130851279847436) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 122060555403356) (lf 97318524477583) (lf 97318524477583)) (lf 126459139874978) (lf 3424599)) (node (node (lf 3825410057) (lf 8707655914397899292686) (lf 3825410057) (lf 3825410057)) (node (lf 137451571470490) (lf 140750642741316) (lf 137451571470490) (lf 137451571470490)) (lf 16913375460) (lf 125354526933016)) (node (node (lf 88521357615255) (lf 122056126218266) (lf 88521357615255) (lf 88521357615255)) (lf 178127595274309) (lf 141304224653533) (lf 126455514972206)) (node (node (lf 15503515811) (lf 8117414159328276348964) (lf 15503515811) (lf 15503515811)) (lf 1540278906820018198) (lf 3162395) (lf 8117360100739585015816))) (node (node (node (lf 10268778631) (lf 8781532961585907662860) (lf 10268778631) (lf 10268778631)) (node (lf 1369129474381414440) (lf 8560172052492199690288) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 134705812644005) (lf 3457381)) (node (node (lf 102265051635858) (lf 122055320911886) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115557138589) (lf 129755660517446) (lf 106115557138589) (lf 106115557138589)) (lf 2056403) (lf 1376296)) (node (node (lf 53330676293663) (lf 114359947362336) (lf 53330676293663) (lf 53330676293663)) (lf 15638077637) (lf 1148555359906676926) (lf 5239505895649074839560)) (node (node (lf 89464347826477860678582308) (lf 129753378816036) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12839366271999406669852) (lf 3309861) (lf 8117459179931387346952))) (node (node (node (lf 148436083138566) (lf 6493947546356924235790) (lf 148436083138566) (lf 148436083138566)) (node (lf 134152768102564) (lf 8560280138883256778800) (lf 134152768102564) (lf 134152768102564)) (lf 131407277777095) (lf 3285391)) (node (node (lf 33537319477261) (lf 7231862351899992031258) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114341567) (lf 9445777915210640457808) (lf 17114341567) (lf 17114341567)) (lf 16443416757) (lf 139650862661696)) (node (node (lf 1008911880453079196) (lf 8117504229121800667168) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1827015) (lf 1157564759124410560) (lf 78074452492296)) (node (node (lf 8560118009301034107016) (lf 107764756545596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69825364451359) (lf 3391803) (lf 8781713103371979554824))))))
set_option maxRecDepth 524288 in
private def p21074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf45e784df09b20ee41f9468f8a5212ea258c4430d1d12be1d5802f096212bc1f1864d17b52e0e5c18610984300b40ce80a9183f11041d08348983b14a425b4c1b98060d0a60cc04b00c9305e25a8b7517b530560f48270982700fc5a84c1186620602607c6710cc530360f9826e8d5f180c3574c0b820e009c0374c09896e301e1b983e097f304e42fd4bdb87560d125c1c3c90b212d8e1e48bda905b11d41a846b3806a079c03246b189ae180c15b46a3803e01a2350c3cb0c491a7601f807e8d3708345de4699807e0202348c06b00020202347c18705091a3609b8b8b0d17001c03f4689894208dc267468583c607c4149467f807e167c59d80808cfb007c5fc465980562d8a312c0271705183e105882c8b13183c2c446038c1e180a303c6990c4917de34c85f68b17181c2c545e18c0e17822e3c6070b8d16d630385b48baf1a742eb400d8d3a00322edc69d0bb5190e32c8642830f1a140c3465f8d0a197a338c6a30d1119b635186a08cbb1a8c32e45ff8d4617fa2e4c6a30b91195632a86b28c0b195430246538cfe1ac22c3c6910b0d18ae348866c8c431a4431045918d36164224cc69b093118a634d867c8c4f1a6c32944d78d1e135a312c68b09ad17e634684d6895719c425543758c560dd22ecc62906e9175e31383748b2318941ba42858bf20a120c3c5d7030d16262ec8186801b1624006458b8b2200322c3c58b001912662c3800c85670acc24c4c0587420fba5c1c0ed011a2e0c0374c038c26165a234c03d076611a41a440158282036c0bf8015011e0c841958089047e0a4a340c6550d0130062a884ce97ff011c2cb85ad0c3e015402b807f01020d3c05782f503622fe25fec02b042611445b1404d8b2e16b402a807f016e04ac0bd404b809601325fdc321048a09ba026c04d05252fe65dc805510270a7440944838906077a5fbc34316ea12d25fac11d17992fce0158bee97e3007c5f7459d8c0e16725f7c39117db18c45f5c5a100d12fa61098998835b14c41f041a780822ee2009c1ad0026069a0fac1f505252f9e13b80a88bf70a1430785fa8b831a742e0482d841a20b25f2c5970b431a742d04be386322a92326c64d0cfe185a5f0c531096d1bfe2968a428dfb1bfc37c85690df92f7e064828904912f76188825a8ccb1a6433245f38c0e17ca5edc08d01ad1416282857e8d131a2426b4bd9802e06922e6c6590b992f5e015844716c52e1632486308ceb19d434e86308b73165c02ec69d0b71016e02e800100b51da65af8447170918fe01380210ed116ee34885ba8b9f1a6431f45bf8b7e1a6c2e745d58c0e17525eac31102cd2f4e04680a097a30c0c5e7c51f05792f3601980729797043c0394bc988160f82117c22f0dcd2f1e1d083e28b53181c2d44bc5804a0d022e9c67f0ba5192634e86488bef17dc1424bc38cca1a64356454989f215225e0c10307c12efe08e8072977b007c0354bbb8be218da5dcc01f00ad171633f85c4976f11244e24bb583a22da2327cbb300d50cbe25b86790c9d0c8e191832f05252ece59984b697632c0c20b8986957f105455f45f18caa17c25d7c639071d2e060158b8080f3004403c4bad804e03e40344bab828e05241494ba983662caa5d3c417072919e632a86788ab70c142ad4ba5854e09f25d1c0550b5716ac34d859497430a2c1438152973f10841f8462d8c5a0dd25cec6130c612e6e0158b9980d62e5e1c78b958b52181c31c45998d2216625c9c4d90a152e4634e8674971f0ad45a446ab81a20ae2304c6090d531aac3544b8d856614225c5c3cb026e034a5c4c08d01a52e1e5be806a8c271a743094b8596ea0d0a5c1c0d3166e167a5c0c06916ff0d045bec5a90c0e186a2fec6210d2216ba1dfc6ab0bf90e660588399077d2d16159854c89331264284481383be0a145a285e28d2f042440946878a3a155a333c2e1054613ec13e46618d321a5a0a7c2a304f9052e0a5828f029d18ee32085f58d0a199a2dec4f7055214222c9c5930d0e135a2adc5210ab515662c985f505091536278850884830904149454b8a2a0ada241c6610d56178a237c6ab0c75093628e85588497092c146824c838306240e0446b8cfe16f221ec54d09b2152a15fc51f057d06fe0df843d09050cee26c84df076d033623584db08dd031e066828b018d0ce619d8287067119be08e82b1807601ca0fec2b103f9163e2c7866e96f7089c5bcc03900e92dde5af8b6516eb19dc30ac6910c290aae15581fd16e70a3419a450f855e143a5b8c03b00e90eee159850e876b0ed426e83ba8bd3086403a41ff8d0a17a20ddc1bb090907e60fc828903fd1436159850c96df0ad42864b6d8876120a5b5c4f30a0d2da6014820500d62d9e12c85a10d3a17ba5b2c447004a0d0a5b1c06b16c3168c2c6c58d0c2a0d0a5afc447096916962d28b5d8cfe19325adc45106852d66228803106852d5e01181d700ad2d5615581f68bbf186432a85de96a7011c5a8c23701012d3e0188b4d839e2d2e0208056969313c42854b478062074422681988c7b0ef426b863d0d461a2230ec69b0c392d1635585f496870bec1284b41846209aa59fc04701012cf62cf8b3b8d3616aa59cc0c305252cde34d85be966b170434e85ac966719e432a85a68bbb168c34885dc9663112425a4b2f87320ef2596c2ad02e60322595c43308f1) (ReplayFast.packedGroup 6 0x128425485f88d5b1ab42aa4dad9a2a357a6d5c45b044e13026d4c22900ed369e188825e9b4b0f2407580d2835b040c20683c30359368e01583409b4310cc22384a5181e2caa6cfc04106a13676106806a980b038c6024d9b8c3219e42594c3d88b6131a328c3e1187a19426ccc541098d337e1008074883f107c66f4d9781622cba5f7c02717dd365608b83ee9b2700fc6304d9181e61a326c7c03b0691363601f8d8b99fe01526c4ccef0725361e09689429b0b18d41c74d83972e01a238ec2770e390ab601f869d0b5635ba00bc2ad066d003e00780168e2b123c2468714803300640d54d8188220e3a363c03706911ad635a86c7013a1b226bfc1370d3935f60828068919b047403b44e989d2140a44ec8cd112a2274223889e919b2334226845111e123364678449119935ee090807085430a8405685f685831bc437d82c10ded35e601e83489aef00fc61480569aeb08545034c1b804a306c6b74d73868635c65ce838e9adf009402a4d6d805601aa5d1c03f174602026b5c11f0a860fd26b4c62f0721359e0178d5e8d1b2cdc59d868c8b8b171431a4d658b42358e31883909ac3074413b819c9abf111c1a14d5d96fa01ba644c02b1911356e0238c9c9ab313fc13f46a9807e01f232bc6a90cad021602380849aaf00bc1a04d55877e1a7a6a9c02b170e0d026a8c03f00ad353e01f8c9c988700946214d4d84b6333c59f4d4b98f22e2e59a8b8a9a9312842c84d47820e347c2d283de9a8b2e9c6a1c6311a83184c6264d3f8786175a69ec5a30b4218543188341071e0e8420383f49a77011c1a84d398056340269bcb5d07c932d60198cb49a6b15442024d33824234c610e80769a5f00440394bb3976601ba696c32504d934ae08980da9a53011c1a742c596c602a416283e29a4f14c41f14c2b879230aa692c5c70ca1348e32683de9a4308fc59c4c25984a036a68fc027020e01a268ec041069d346e5ce8340995b03d42dbc02b00d1028e05d80e5011a028c2db8b3b19592e4e2ae8557050e2e4a68cc11d07dd16062c1858109e21432599c02908922cca68bc56705de0c72172c2e51749345630a8633072132761c88cef01012f261e18bc896b7168c2d0861516b632741a14d1380823446687882c8c4712442c786229a1f33741c84d0d82022fb45d34d0b882a0e32684c11700ed341e01c85e88ccb19942e7847909aa0ef264ec0410b2e187c02a805706a20a7464e4cbf80820f0c65f45e583be1794229401582260052682c11307dd19761188b3e8bcb19742f24c878042321a67dc03b0442116467d4d039a062e545d34d03803e3406080806899ff338c1c74cfd823a320267dc07106920fac2634c299852165267cc1e9043609c267bc331028a05fa67ac3b109c533ce198827099e333ac1c74cef8b6a18e2676c5910c5d33ae3178b3b0d3917862f0867a998320b42508cc099d318bc1c64ce78046323c672c39119c7167431c4cd199a20d42670c04118c3007c6304cdf8a7e0fb266ec6210c65336e5c283e4966712d4599806a99b30e445ca806a99af0f242eb4c41811a310266ac0210b32321a669c02700d533462468b4a999f2cec2f64ccd883e0fc2665c2a7019133260e1826a998f167402b4cc5806211441a24cc3808e01fa660c6210bb132fe1e383c5004a0d3c02a80af06820d0c1a78351075210cc31e4cbd846e020a5e8c0df17a2036a65dc11700e530fe1d58c4d0c9a30fa65cc52908320f9265bc3a10681327e0468c9e9807300c626c02f189932d6110807499670104010882d1862321a1bacb5d06e932c62668caf8d0216ca656c03f192932ae010803f190e165459d8c948b8718842e141f5894212d20f2c1e503e932a61e58590994f2d840374ca586020af2651c0490d6530fe2068c3e9943165c2d086a289af180c26b4c9f825e0f2c0694c6181f231846434c9d8366120c5d44c9b8bf619141de8b2f078a0f7a2dfc5bf02c9309e1e4812d184e034a00bc017035532662fd8644992f174c2d84c95825a01fa649c13500fd32462338c5e991f075c5a54c8d807e0152645c02b088e32265b08068990f02ec02a4c85844e320e01c80709903088403b4c7f96fa2f6a63ec5bb0b8531ee102806a98d313dc6344c7398e62cfa616c035185931e609b808298ef109c1f8473988ea1ce263ac475069931ce2d685a100d531c627e828098df02340768b8a88cb06940d4846504f931b629f84c298d711041a14053982616ac029447d831611f421f4c698552142a633c0190351316e62d81a698cb10cc0d9847909de198c32e845298c70c045e74c6197ca01a262fc21b098131761028b4f18b72f945de4c59820e0eac5c04c578c26166461ccc391779315609b807e8957181c2554c53809205ac0a4814718a31a140324c4f8a7e12fa626c3ab0681312e1108b709893167c037465f807a119c1a445218b0a160c28e855e860b0c14290855e8bf3114c32f85f8988f17d41424c4588821302621c1db00ae300c1a04c41879618b42e380d2987f0f0c1ef4b39818a2ce261ec5a900d130de2268c36987711341a14c398056069c0c98342986f0d0c61ac4750c2218741a84beb97d6187a619c3a1014530c630e8594985f00e410c8070985b07bc0324c17805e305a615c08d01e2034a614cb3b00fd309e2e285b100fd30960a180df1847)) (q (ReplayFast.packedGroup 6 0x31343268eac9d6300440a0810f01b52f7e5ac845104222f7a756c3c9075603c41ef414d829a20d43d68ead070e3abe7558a349d5b2fd45194eab9a8636fa0f2cb3903c93aa606687109b8b088c6e24ea7841614c425d4bdf8a622f7a752c47509213a46020802500ae34741a88d6f015e3a42751c1411a553a861c183669d3f2e9413e84fb07e93a7626f855e851f01241c1828e83d700d406281ea8ceb19d425d414d829a289a5e9c0e9017609dc5e94e9b86862dd425c4e99880e365265fc61d197e1642745c4a10bad18f61d483a30c79120e17f855c829b053474540c1975206cc06084829d2f105c5384d37989a0eac07e8d370c2d319602080250c6218bc3198cd10c2618742cc8bc50686367c63280569d2b0eac4c24e93930a14c44b74e8b9d162582748cb2f0c762ea2747ce7913413a361058da6887f062c21f4e8b8f5a3a1c1c18a1e9d0f01047434e89894212da604c20b0a62040c6044499812e1262338c6710cc62ea2743c3911d0b335431946938c6636022c9c5930d2505365138383029a20d273ac3c91a9105360a6896097bf18644acc67909750a3e616836684931144223895882cb114473b414d9cea01240a6828f052202cc1c482490111053673a8387029a0a1c064414d872218e42ea80b700920e245e6814d17be02220a6c0e3025605340b281171ce539d61c3833d06ce01246168e81085a39d25fbc03108a2081c5fb41e583ca0192741c02f1b593a060198bcd00ea39fe090822c9cfb0e445dd8258973b0e445ce8e3297bb082c5ee4e7b8c3a20b2738c12f1ce139e668a8b589cef12845fb4e758e1239ce2088bb09ce303a45ea4be184162f825c4c0e5171139be1e480eb07bd39b618c841302cd0b4e13b82d29cd70f245d38e699a9218ba733c11707e5399608a822c865f06b4298832e9cc72e442f74e6188a2081c25a4e5f81fe059a72ec0130cce09c2633c01118cd30fe4af8a2b187e28a272dc20f133d39662d2806e928f050406e492d925a03cc0858946925b24b407a8aa692e3041c08289709a470eac6918c4c96ff2dfc0374e539ca626aa72bc243029202223fdc409082a1fea72ac32506622a92729c20f141539460828a049c9f087c726c547098d2df65be8c4c9c9700ac66c4993881210544c94e49989a2612723c21f1be133460208cd09c8b38bc6c04e438176321c00380a09c83010441640d5879604bc06a4e3f882e104451f4b238822106c59141eb83d601926b8cd71068138f63188dbe9c7711347144e398aa21c6a71bc02b1c5138d605980c89b7708546dd4d61805a3582613c0eb184d156e343855a9667084c5994c37806230da257c373095d35f60178d7c814700840514be9842a2fa2719c0311875385e0118c3a97b700bc5ed41a5806a0692705c2ef1c1536d62468db49ad7109c6b54b6381e22d8a5d4c48d175135661708e1689e70a9c6ac42e589f60b92159c4f3056538c619282709c5f2e741a14c5f88b6317a716c441098938ae08983f0849f0bec1274e299a2a0d0a09fc13f02f1384601a8e109b47050c190817e98ff00ac63f8d1e980b368c60285b69c4f00ec0384d6f808235ba61fc0fd187d302e11480748bfb011c2fe8b5296d308dc5b44b7d96fa302a2e2cd810b8a327a6a5c08d046e352a202c22d16e10bce17984049c4b08c434c404d807e0132711c03f192538861e183e09c3f08345eb455383b6154c5b24c9f81ca327a70ec2270989361627a850699d719245c883df06e612d2664c2311991331e1ef8b5d1b09318e0eb80231ba11abe6758ba68aa7331c30d45198786164216dc2db18c50bce1798519056e1abc2a9455b8aba156c17f82e69c37145429a4e1987f6365a5d2c4ff1749140614f850086031a943308502848f0c04123431d842628e214ac2950639385e151827b89f609ea70ac57d055e2d22709c213133d38460f381a89c1f13c42834e0d86121572705c5671c1314442aa4e0799de31e2702c3f308820e841a24e038a860fc2650c135127d09fe00f803f1942015a0d1c2a509fa068c13f4e0193e608245014dff888232226fec043008a17da154c2a904f937ee2fb85e7047937e6118826e829f13fc0a740e781ce23e407a898481cf039c080893c9bef03b448a4df58a82130a6f9cdf3111a04bc46f4df3826e04b44c34df18a8e130a2ecc6150bb137be27a8b6e8bfb17f44164ded8106333c12d4deb862614b42bb4de98066371214bc259052e096a6f3c20317b937960908dd89bc7045c0384c7b805231ea6f0c2031b4d377e60982371bb935a659d8d689bbb333c12c4dd9807237626edc039044601d26ecc22300e1373e0208dce9baf0a9c13c4dd5808e20b20b5c049179a05ac0444b85970a0f826e9c4df09b20ee2676cced0719323e021813100fd30a661480548b73008c647443b8876120202cc0590b7202826e8c03f1b9f0e446718056834f0e4467181a6986300cc03a4b4b80822d2c618882c975701240f881e3175602226e6c11b043a01c26e5c11717993726047813f01b5371e15282789b8b046c03841a583c206240d24dc383ce09c26e0cb971a3d36fe20483929b7b0dc41bb836c9b7714c42508bb29b7331345ce8d0a9b6f0a9c0654db5836636ce219847a9b6304d46bb4daf82661a72668c0250c6218bc31986130c3a166466883428bf3) (q (ReplayFast.packedGroup 6 0x2ce45be8c11084e291233bc02b1cee11444d0458183e6080410a86771caa30522afc02b135a059452845218a42160428684d90abd2e0e2508768861301f41be8308944b0cc4136408580fa0df404249cf99a20e423dcc52b1d111d5619e8ea0810b021419e8ea100f919f675b86810cb318dc1c844fb88a23a6a042c07d071201f41be8084851f012472b8b39047e30340b780888383070459c41e58092031672b8d20810b02140628e4b15dd03160f281e9018a021401584a11c962fec54d41e580fa0df403e8389010a0a3c0158e7708a20792147c9cf1355079666c899e810b01f41be807d040202140f48215067a0c2414780350186012472b8a03064a079411f82668783103c1c643099d720e0c03e40b5878202d2173c5510ea9054e1ae8ae2810b084c4d0407d80fa2f5c5c1407d861201f40158215010a2a946ba84470686186430a86790c660e4454d82e7140a10941bd8a0b196e148c1f68def0742038c5c0408597062ee403e865911522e0c27d802b088e0d0c30d859d0c222cec30c8679064a080433e80851b86111c3dc82e70f5d0216192842502a605fc291812b196e0dec3db81e706b6099c5128231010913ee01584470686185431984fa97070c2451b44af97063132173c529020e12ba0a9c325084a05fc1738ec106061094762817f173e054a6fcc5231bdf10941f84cb7894212ca5dcc0e3191519f601f8c8d177202dc0e1867d02f130a601f8c288cb30c2465b8be90cb10f761e183dc97d311445f44cb7996e12b419e8ea8996f084c5f4c447134d12be25784b2968339a41c84539880e0e3a184c8a906120804109853906ca2d045f4832504da09c411881c30f3200fc5dc859516762cfc7614b41842a07a40628a028a730c2410988a90a722d040f98677842a084c1008e31137914e65b78309042a080445481e906ba03141358a9b140208c46ad4309915201f465b8d6b1bf2094c76383650cee14e41928bfd061130161b983dc86131e7c5de85a1061114e624484ad005610f46f78e77180a114429c879a8cef094c33b4ec797fa0d94264848904a61e7c5de8b5b1d870d644e64e2596fa27626fccbfd13c532de03e8cb71479204e11d8239015a204a65bcd6b00fa32da6f7c4890fe22ef45ad835915c132de1bd81e9018a094c2568677087a301438c8bb38a52281233bc489084a0ddc1b28b7f0a4637bc01584a1096e2ecc33b80e30c2a32dc1f74def8fe22ef45ad8ae0980b14ac38c4b5b80562d6a5fdc52b020a2eca5b7cd6b04262dbc4548b41933e084c3cc802b1bf22d025b7cd6b1152289c0f487ad168308045a08d4e939f114432c4583977a2f946464555864a085c71245398a3a2ef2120c63117223a22062c325180901f66f7807d066200ac2aa842906b622a406282010426370c138826d00c608c40c18c1101c604ac12084470686184459d80851339090601589cf00d10316198842906b600ac2c184470686184430d8b3b0b5201bc0718ec5030605fc0628063025609bc12082310a72021476145838b060d6c214833100562dbc031826f046201ac4e7c59f0b462cec30a8b59167e273a120c331048209ba5b7c3310056060c60880e3025601bc2cf85a3167618545ac8cc3139d160e5be833103ce09bc6e1821700560dec51b84470686186c2d4806f01c6394429cc429030605fc1838bfb06f214f429c855f16de160a2aac07d1d8e1554109899f042600ac6d689a68aab15540158dad17fa2772763cdef00fa0cc40158dc30402085c7258a9b145a111c1a1861b0b5204140374e259c4a09a228ec03f0b3e168c59d859900fe020428e80549d8b3b140c14def80fa3b1a33ec67d04d12fee6f783f484832fec1204ec7867a36f2762c0b302fd37be6f7858480fb01f46ddcbfd1341303e28b8c0e9a37346c1c8407d80fa0cc46dd82011b861eb26ddc07d1ad60d943d64d6b9c96289a602c21704e11aa60858dba80fb1aa403e8331115230147628c59145130165de85a10c6213ee1c88a2688bf117c27d80128d531aa4109807d066230146b5899f1d8b08040158d4f046209a46fcc1c31ba135ae100833103d209a41188d4f144d3016354821500fa00ac45383910c62184c1a083a11ad6228a354c8a90662109c015806b0b3e2cec2d18599007e015405b805703860604137867d825608c4354451d815a0bd411c867c80fb0cc4214807d11520c2424ec5a10c263012184c03f0b2e16b45dc8699038637e203ec37b08520cc403e820104da09c424e85830b0a0c2428e83790abd01f62148331005601ac762859f0b4600fc59d8599177201540e180b704de0604118812b00f93b165be88dc9d872df456c4b7f80560fb41f883a101c62dfa760c11907e105360a689f29d7f05040bf4c4981da32a46244e21881a38820a6c14d144d3af61028cd8829b053451c8ebb80563ac61068cd884e7070c13980129a4f12845af4c658056357a4ebc11301b9195e1d583c31a4d0b6617c82d9179d061e0da81868933126402a45558cb2114422389d6883b155432b841c96cf2d9c6ce4c578c6218cc62b8c648bf3129c2fc494f85460a4a4a6c94f08ea2532756c41b0729371601c8dc497973ac45e5414d829a289a692cead1a4a30aa75bc4a10999053675b814c9d730cf41b44eb780a20cf475ac38306d1350e6a183909d67) (ReplayFast.packedGroup 6 0x12403280111b76395c1c38087024e2e5426f80b50525049e0158067025201bc2d186150686110426084bf04c605e40c083e9024d05860f98049002e36ec62f808904de0504195816d04f204a46a983a10d6904a608280ed1251005e4b58017025235aa091c02b0c26068a00bc387024630fc2bd8016824705846b58201067a3a842a381f3024610c461c41619ad606bc4ab401782c2005c094c33d040204a20b0c33d042e05841fb896482c3005c2c5895f024610c41218161067a0ed474a87008487391c2c54017867a005c10bc383065904a669c8ea0802f18141c380168247087c5754017802e1d52070c08701c1005e00b821f04e20c9c218812316fa258a091c54716fd005e1c482d308ae090c11f8049010e048c13884c305b614fc008801700c9048e22b835d00560cf4131812302520044045843100ca2dfc10b80b712ba151424f848709c20ee41f780e300de168c2dd80a112aa09dc4b74457805625c403785a30c2a392216dc02b0982130c2208bcf0686038447a41238056019c131812908622dfc16d80e102460fbc1d088f5068104a619e81290a7e12fc1f98457092e0ee474e857e85a70e0c19e832d05a6080413542d385a60e1c34542d385a618161c1833d066f317c1b342d387060cf4169832d83e60d9a169c049070e1a2c044802b04d609bc10f830b12c20cdc1968a2f16b62a6c03785a70b46181430a83430882274c25f852305a528be5178b9a866f0bf41c3802b066e03e403785a30c2a0d0c22084bf0a7e289c7398b9a842f00ac22084bd06862dfc10b48f58c3616a447a806e825300ac03380e3025201bc29f85a314a212fa345c0c500561a2c07c806f0b4218c45768d81161d147e024808902de099a286cea3028206042158b9501c2136428f83050a1a15fa5cac0e101b6044415e4b8f805638ea591c5471d812bce2a18ec0945f10446ff495d856a10c44ae4a239446084c4ce4a099c2628ba4ebc4171645106620c8af28a930fbc2a483f092bb2e3c28584f507d923d647a80f312b926fe01f8c86935b0eac5834951808e30da345c0c513150aee14480ca8287050c15d89d685d304b43458da4817f02fc51b41a39c5a0d0a0c7c11f064a087c2a382e91c9e068c71840bf817e0d940c78c591465063e0c7896b12a2289c015806b0b4618541a18441097e14fc015806b0b4218c41c78961083628f24a8cc5f035e25444abce5b153525461008e4d0882322407c895e8b1b083c4d6458b92ba083c4a841af8af625820c7c96b017e22a46b58dbb03e600ac100826b098208c422083430c22186c59d85a91afa2cfc5ca409181220ee205fc8a9141202fc62c87e8817f31644b580c50056094c01f8c61035e080405f8e43020a110422d83430c3616746a88c8d038602542c5818f137e38c44ab41af805601ac6a985a3035e1632721ce1912d5282645480c50056094c504806b1aa6168c30a8343035e1eb2504c96b040238642208c891be204145044e1984021302504c49b141106be277806b0b4616640d7859e817f00ac05f4d3983d2116c72e8c3c997f04144514c5784d21fde14487f69873131c69c83f097030e3c01586310c5e18cc2d086130b3230e462b8343068232fc2c1c4ef074617e20d7c583007e354414e8499032206ba05fcc89170201a42d185990b3e13bc01f827f191a12640c980bf035d026e04d83409bff106c58947fb971e38540c147f7850e09423f9c7fb0fe6103c3fb4dbb83e635d610f8e309abf00ac0858e59179314b45e44d5d9c9e2f3c25f4435843e36620d7c1af086a179269cc0e31bfd34d61b28a069413080413582310056282445184c108820d0c3088b3b0d321f22635c12d1b49319e2208e4492d7031451c416192c610544b5415b82b605846144c158b3e168c59d8599182928260628a08985b332434c4c15807e3544664808098230f2c09b8d348a4f149c25b4bfb826a330a5ebc35d143d2cae69d8d2919862cfc0db8b2b0c7638625cac35d152925961c3896496b7041454d4aeb864e09c2062c07d0056031422383430c3616a437ecbad12c1031606286fd0f2b0d9451b46fd8dfa289c33bc0f917e514765d38b951a71031606287ac84e7024427140c5818a2d9430d85a9175a1bf210bc9711ab9031651b80c506fa085c0628359005601ac5fe8253115200ac50f851d16b5085e6dd86fd040209ca062c2170f5619dc5b2861b0b52085c5d680c48cef085c33b8aea842f19dc10b807d00561ecc6af861b0b522eb43ca42178cee085c5eb8a36977301ac2d086310b3e2cec2c1855f8d3a05760ae838e842f19dc10082170abe09ce01580f901762eb464485a3088216642dd805b04e6390a4d3c02b1b5a28da2afc07d005636b44b342178cee157c5fe89a701f2322a08cc21702322dbe63380da94a3185463546778cee3ae237ec07d12c119de1c18b6e8b030c9c134457b872218c42d08bac8abf2ff403e89508a9f18c431786330b422cec2cc86a30d3a055c646430988fe134c2bd849e818b01f44af40858a9e1bf42b5856d0e1501f603e833d010a0e0c1be8366810b01f41848049018a02242af8085185a05bc606455f86623032042c08500fa0c241c481f3018a157c10082151caa099a062c30900fa160402480c518591606042807d06120e2411f85810abe012472b80870cee)))) (q (q (ReplayFast.packedGroup 6 0x8c5a64b95839e076c4ee45bf825e16fa377c2050ddd264e20b899296b7108468c41878872061a595c21b18792c4e2278da080b3008402c4afd871a2d4a57bcb3b0e5d2bc659d861d165516fe64f841101ca02ec2df424383a20e4422482431d492bae5bd860c85d318c4174862e955311346b94a538046073c02b4a518b9604f2517c39119c63232504c1cf1b9d0666103819889b7138426d83b684c7111c2508b910c26175c1318cb693db36b40008c9c93a711d475b42fb840a08344f3418185f60c1c0c0497194b20eac53849659bba02024b1c13718562cd4661495f822e0ac24aec1170442389a4abc53f18ed25362208d8e8caf042432b44998042126247ac2291af50ba62e08b3b05d1213e59d8b50902312845f04755823634c23a8c417174e18c43248b91181103d607a86a28e7304546ec472f825a330a25ccc0709711c8600b80be8ce310cc33847138e26082410289ba8e27294c10789ae8ddf083c4f646e5909e03c440846b58d6a2c2c2048af0810b021438746b58816103c57346a196262ba420a8b0285770a4415d468b81ea01a20adc01f02b608045dc44f589ea142a342c02919b1194e6878d9e842700a410940d38b82034a31ac3ab04ee1bba315c21b03d2116c0094625872233bc6094623823636a2306c017029918160878bcc8b77087c696458d8056322403580e31a79162e22c84be84af333c12b457f8066302a2a7c0210a93076c6e74541999e2f7228fcb3d0b6d056e00f854f0a3e0e3c0ad86a28a6f0874092438d96760e3228fc01f1829143611480708a0b023461344df83ae016a070c10301c1115e0dd8383144e15ec430440d95ee103457e43d1896e0cbe2988a02865b39d431743279706349c0008e7b0ce50c0e00b87b48427084c66c42658ca618d2120c1171976004406d80df0606308a0ddc961065a289c1328017064e09041e881bb08ae0cba242c48516e1125e69f8e3c88af00c471d83f7802e1eca1e8c3d107ee05c401180410992321c22b85970b2a34cc02e861d1b3e285c1588b71022e08844a68bd315510fde19e81e487a3344c4ee4241802e0994513832d064e0f4474383f7092e1ea43d78b710402087412087a6892f34cc3d987a709271124108840183ea19e432c43f79d0e06ea1e8ce8708010c9e513826507ee0c9c1e88457065f005c19780170909115e0208c870b3218cc5d38a431896284a197cb710fa50c9e1328a2707ee005c2498e8708ae3a1c00b832f043a04545b887d5064e0e3620b8ce8865f3a1c25080170f522dc41c382010f5e1e9c19787b08483105c29882410719124e743844b9a8a1eba1fbc3f704ca112c1e880170fde33ec3d4448584421fba1e8c33d07a1112e1fb8265065a289c00b84010896115e15887d288970994513832d07ee10042508d33002e038c08b83910c622e4402e879f005a1e3c04687a916e2080425a84411b1e280c1d08be68803005c1c886310c262d643cf43f79d0e289a1e8c01703c90cb66838264864f1f5473a878c86370a9c74f42d3888212fa132c26104ca258214cc53f098d0996670883484c3005c3d6423f843e11647264171804605c20f2c34b06d106ee00b879e835f0104660417183ae2d2a0b5c0170fa5051e23a81d70892188c6cf4127843a045403b40e18a620f9200bc217035e005c65180491cae038459c40ed96f62aea00bc017042d023e08a8a9280df0d8c51b4017809206bc72b8017006607940b5401787a20cb40dd8127064e06bc1c382d3002e01244e28037011e051c0448bab0256314c03280b70a3e05c41008823004e08fc483808d01da189403783c90b4627942dd8c3307dd08fe3508902828f11d41a58049035e395c1c382d3071208c411f8b39090a3144032814704ca1cbc0c08407072618dc31786810c3a134463a8401134906ee4e9812787ee00dc1938835009206bc72b847506960e1c0aa82d30712094c0938089046208fc59c848500ca070c13082650302101c0dd873907261cbc3a88721041e18dc176829906361a042c7860d09a2124424986610ad6112c28141bb83021b944ab8a09031e06ec2614127809206bc72b81470d0a049c62843f785a60a3e1a5836683771504215408f8092395c1c383890282022411f8b3918a2019404782650a1906be1478357143e06bc169832708ea0d2c019804907120fdc04481bb0e250fde1c4823f090a1c4a0d7c1af07a3005c19fc361142106be0d78834865b005c1828a10835f06bc513432785a628da182c357143d06ee0dd848500ca0a2471a40a1805a03ec13b80a085b727fc107899a85a70d8c147c0171421098e1e8833e848718ac31941e58066090c5d5416b80ca34840b540e183ce328c11f80e0802f005c68381e51341090e130807483cb079410bc389147507960f280170066337c0b241e583ca28e20b2c03102c9005e00b883483cb005c0b6ccb510690586076892a802f0df400b41298a92374c1f7401792d60cf400b8ea0810f083c4d04017802e0e1c01581f318be36ec043820112ae09c409484c108820d0c30a8633078228d2094c3310b1a3952043c017051e021a093c1e501c30124044816f04dd02d619884270305021e0b081f3009201940088389002e0e1c1ae8dbb1cae02d4195808702f206040938113172a03842158537060a141205ac23f03e6) (q (ReplayFast.packedGroup 6 0x80c40f46a7988e11e2352c01f1745178e1d580a283bf07240ec80251a2a0d041a180470722194c64e862f0c662ea411a8b3b0c3a1664748866b17f21a720cfc19f0bc6077a350c00b03291a7e2208e288d2f070c05b80648d2b076c18f467f823601ca162c0ef005e0b12336c1d70dfd1986023813500fe325c5ea464b88b621b2316c03f1885180e1e186028c2f11d45f54603881619422d5caa5041229ea0d5c1bf16da06aa2d4c20d054e08dc0008b668adf25e45d645299722192420a8529180a30722b6c2231c4d0fde53a83f711c1159653b83038606238a27ac39f17a101b66b2806c855f0abc27a455988ce13022a9c21d186114de014820f00d514d660982371961145e11b8a1a8a2b381c6df4511844a3932280c7570eb215c43a744f7884e380a279cb9718f513a65cb8d9c82df0e840b7428b85160a1c0a844e78c2e2d7430c8679021214c41f184b386e612ca235c1cf00460c7a162c08d07920eac62686110c2e2cdc2358b5d0589139608a821d1c4d13761008c4485fb0bf40a844a78626080c12d43df87560f7c3258615188a2f6a038c22100e1122e20483c3198d10762508b3287ff08340fa86730cf62cec2d48b51000236721fac4091b810f6e1038a5487b3081c0e78dde87af35a466143d5971635fa1e5c1db1ba1034e6bf81370796023406985ac877f048c318434783b6377a19ac2370aa21342199c03f0aa50c8e253847a863f00fc6a885ab16a1020e11b86730cf619e404186290be618dc344825b0ada0e4a180cb710a6e0ac2141c56505050aa627b82a885ff1a1c26142fb9312075c4aa42f98a623a22177cc8508ce197c1f58e1c85cb0e844a642e196e239fc15842df8242151c1f8416f888205ba16ec4a10c590b561e184090ca10b1e05d82bd84ee1ae215cc67f17790a9e11b8964854b011c4b240838ce618a433d85f3167608dc3448b510106096c14b82ef1a920ffc6fe85170d590a3615b8d550a6909f624586e083c3046c158419f85ea02b42ac4189807e306a030c70b0e1a158c387401b854a006c16f82e107e201840c4801b054a0b7c170827d146506261a383b482df00ac5c38344819320dc4fa8205134501866db801b05ba018427982a701ba0a3406440dd806a0622068c03300e1018603082a501a2078400d82a713ea0c9406440d180360b7c170827c80c30a9c065801b19960c7c16e806300c2305400d82dd199637a40b7817703c2034416f82d505c20ae406e827d0dc61b0c0cf86d4857309f417d8877040e20920f0c1e1054b05dc66541e19b6e006c16f82e107ea13cc16e8035054a06260f08188854b006c1468cca853f04dc692428d863e2ce213ec2f9176d05864f589e5139236e44ea40d180360b8416e84c680370a9c0b0801b1bae0784065401b8cce0a9c00d84f704f9006e00d80d0850714441fe82f70839034615e86f680370a7c153801b02c20a3419982ff066a15840b782a507b613ac163851506461a9434f8661077e0a0c068801b054e0584146833302de1b62141c2f10d55034617284e905060ae406886d2854b0a9c00d8161051a0ccc0bb870d054e006c0b0828d066605bc36d82ff053e034415e801b054e0584146833302de05cc0bb8ba507ea0f5c06e8916853f2e9438382a700360584146833302ee2e9438082ff054e006c0b0828d066a1584199816f057a2e941ec829f0e5a1d2c17880d1058e145415c86030d4e09f42728322853f0bfc1ec82a70036058414683350ac20ccc0b782bd174a139c152829f07aa123c26e8301064513765d282a70d2e1d221eac56107b2139c28086950cda1bcc191c2c71c350a96394873105e203441638515054a386a17fc2a700360584146833302e61b3a044c049011105865968c2702c10b9614f84e882c30bfc0b082e50d9d0bfe0b082ff00360c8c19c8173174a1b2419c817302ee1b4463486cb07aa2c2c2b785650e4d0c8e15383230191058615386e502c10c6e71f898482c3038c4a782fd057a0374071831b1bae2cf40b042f981c60be45b0419f81a224f2049caa5153a103c54d405f8d6a1a8200dc2a7019623dc153827d09ba024c27e8dd700c2017c06483211846067c00d48f7854e032415e816f02e60372079c0ff01e623da613c2a706361b960bb80c8831306240d4469789fa09f20b0c6970dca041c0b046e58d2e1b9217fc2ff129d1a5e08280ef0d2d308e15380cb167206247084c15835206244a742f987b60f6438042bd854e0be413e84d905792ede5b086cb07aa1b225b0c6d10e0e0f5c3864b3d807201ca55cc39119ba34a24a9c3c30812254a4cac0471a2125e659e8c9292ef00945b08bbc89e3141c5b584f1097d256e096838d871a01fa1fdc6110c2a2cec30e8633198634a41fd838e92a70eac6a3419d882e336c5d341979be623e46508882800b067400281968e6b2edc55c473392a625da25cc649172212e2124c33d0492254c4ca44fb806213ea245c73309161cd24a9c95312b611344bc4953888e11244a94c09851a0a1c0fb4553804a154a174c2e9174d301e6c48cc297d7007c5f58d3a97cf00046d64bcf808e2e6a5dccc6f166a35fa5d9c0411b152eae1cf80de8dff35442cb86131c2d14ce28a8533054b355415c427b854a09ea2a5c2f10a9514ae2958bb3154114ae29586fe9737324c6778d80969b) (ReplayFast.packedGroup 6 0x3a1c4b043e593ba0f9429f84550972135c1b1899a89af162c3ce44b9872218c4309802f09530d0c2208c4e88ab14fc271858b13890f964ee896109520f9426b84b904420e1c3cf83631b96115226bc89506c61dd21f2c4b90442135c1f28dcb0f3d135e1c38898897330c43cf44a992c201044f18c8719c63ab222ac99b07cb0f941c786310c72184c2ea81a3132e0f9422a89a48347151c11488f5003a068a22ac8fb1ce226621f2c41b082227aa1f0c2110a62040c25c408f88aa20d451b864506c6023a1e3c017179a399461842f3915e005c4fc408f947225845198645011e25844d083c71421023e04783e501d60bcc07588a485e7005c4f740eb88a22cca047c3e51cf203ac17988a5082e0e4c317875100660f841c4808f00e50f861e18d4885e728541c388a481d70f9473c80eb01aa2442075ce79082e0e4c31885c10c921d4407e80eb079230ac66b8e6f16c60f8425184a5074a0eb426b854a81d724c41c3888081ab105c1c98631078618e42ea862f0c4e17043a880eb1cea04bc06a8e6d05e50f961c586f313890b2e31886390c9201742ea83e500060b2c0b440d1843a045406843c7974e18bc59d8c8f167e18740238b9b082e2ccc01887311ae234a422281b7165e18f432083c70bea12a46764ad19a8a2b4234bc3111bc21a5c0b447498e9228623ffce7914251fa61c488ae8d5f045415841d384a60ac47328b7082af2e9c3178b3b167e18746cf81b71a3a18cc2cc86310c921abc0988133008e2e6c20b80231aa232340e98157193519164b08645154a1eb217cc21105f11c4e2988bc08c8b258438989d90fd22c1c1cec39d072113561c28b02873b011c5cd80230c5e18cc59d861d0b322cfc6478daf1b3e34746a881b703a617ec3358645077a13541ce8d4908f115065a982370a811c4e4ec871311ba0e2c0dd838914891c4e3f48ce5169a29c22ebc1bb0ffd030602080251766367c02b80c10685067e02383910c5e327459d819f198512a6254847889df2f141a18b4d15e21652265c0250e25115622a8a3309de32d4436896109960d8c65a88568997005c65a84cb1012011c5cd838510d5132e5d3862f0c3a2cec3188613002e32d440d8b33006211141a08809099621c2277c455146613bc41a44cb808e2e6c59f8c8f1a7634a431e84cb078e175a277c96109de277458987ec89df08844b084ef166e00ec22c8e270692131c25ac0e3074212d259bcaa50fa52cce5d380311c5d2c4e20b8b0b804612aa552c04114a33a145d3451386c620ea22ac513146611544f8c06f142111564b08ba70c6616644f8845513221ef222ac96108aa1eb24f8cba70c6616643cf89918082321a44dc02500621e7a2fcc9e9136e21dc44d451392c2351451944ef87163ae2271c33d09dd13161888be2896b148c0ce44ab81762eca22acba719c62d321e2c4b511a10ec632480eb0792335c1f0851309550d3e2fc85d6806f00dc0f3821b0cbe119c1d884c50a76115211dc4a1008e0e441968c9d092e18c4317823b1d162cec30e83c519860d3c05884e3027916362a3858c9317264c4c8458d93160804169858c9317048c318838f080e30e232ecb3b0cb926160f380170436116c67c826b01ba2d0a299c44d041e14ca196c32d072111761d9845d1b1d19d61c884490ce925e611b8c9c8977103c2538bbb07250f8e1c886310c5e19245c883e307c22bc425d49559a1614b420a8b8490ef35a45a9475780ba176c610465b843a35ea0c9c0231b9e1b9c0c987108bef008c318862f0c66184c2cc83430682015c0c8849881a703bc06942a1804618c43178b3b0c3a2cfc6618d9f1a3a373c11c84cb047602c40e985d70a320a822f2c023008218c43178633167618742cc8b3f1986367c68e8057036e0bd405881d30bee17ec2e5866b08f210dc2eb8d3f079204f2150c5f70792294214ecd4f07ae0bd43298477008234441c886330b3218dc2c78877047a07742f3805b054212520cfc653036e373c517829d033d13be028838b06d1138e2e585cf077910ce7148d1b0722273c3298dcf086613bc31981b30b32179414e8d6e88df0094229c3ab1a3502be1c88e291a36194c317863309de10cc30e859908a634746b7865b015e11ba0e3c03f004637445178391193a071c0e9862f167601fc056875688ab06a4009818b09fe138a115c4550455253e3e98017119124f6100806c8a6b14fc61c820116fd02ae2168708814b128429a40038156000c052491797da3ab237bc6f70d9e0b0c378424f8512093a1a8c351072123de6478cc3167e04cc6fd487787ae2ae46ad80b10eaf0bd46fd474b841626ea1edc21107b512d628b8b3e8107128404184b48e9318344714731871e0d4666e83508e5b009451747298fde1c9e05d898a8e27077c6e7470f8caa15da386c1150a191c2e0158c728e0f33145ba8e6088df11bc59747019ca620fa37fcddb14a91bce30688988dcb27744f08475139914ce0158ca685d70bac29946e393e208dc45346e19bb6049236dca5708a229ba27bc11f09ed1b661148e4c8dab087c6fa46d3802e1f2223ec02b0685115622a847c8da3007c5ff46cb804e3122364c4a11625115e0aa84568d87008c5e946b5840635822f5c13711f117362e685ea850b02c41424517914a145c4f746ad999e0972144c28916e51aae389884b1086))) (q (ReplayFast.packedGroup 6 0x132450989f509961eba181c0251ba1035600b88dc8183258406080d506060f9458a430381aa25840608b7b1a8a2b3206ac96101aa03046d5830306c62e9c31985990a950c0e4b080c11b560c0a060c0c10ba50f9664284670cbe12d470e40d5871222bc6d588e2818336ac58340af8452258406080af01aa0f942898e870ec50f9641b8d45105d03564b080d507ca11740238b05082e256c1c986310c922e4448d8739088a281a22ec8f311d639ac20b8ba7110a18c439c864917222314222c4b305ca03821f2c8af14820f9457e8d071a8a297a06ac96101aa11846bc83a1088a011c2be841712b62e9c318862f0c66192459d859901c22cfc118845d15fa1bfc10c81e9185e280c07184e50b0232e4490445d86c6321c22e457d86c63a1c3d7444588c235e41d0896111ba105c5d386310c9203846ed8a0281ab03546a28a10873b011c6a28a510fb5035606a8b09073a07bc0238877193a08c44fa821904d50e76509819f0f5d035646e8d45114902be060822901aa02bc4378961192221a4404839d107d02be11480c101aa20f441d8229018203544b0864b10d2202405781ef107e0e7410d8b2b0c56384406e818b090e127c634857d174e09a432e862e873b2bf441540af808e06341ce8afd1736317c3b280af10850e76023885f0ee22e6c05740d592c20e7406a84450c1a2ca44788afd1a0e2a1a306c38b149a238457e89f9196a0dba222c36316f62e9c3198599088a152e0238c870f6911161b189910f090e761ce80d487cb3514567439d92c22dec181cd4515750b4e6a287d881ab2dec58340c184520e1c41a89611466105c1698aa50182128473583930c6234fc6838a730ea22a74111873918621e42060c96114660b4c0608aa51a0e183454487511bb62aaa060c4ad082e0e2c06080d509420e4c1f283030c6103561c584450a9612b41c5814d14c60e7406a8223126a0454641444595962bac3fc40c1895a0e2c5d38631018212841f283039a7e2852060cba70c661664317861d0c62184c2568417031a286c1c580c102990b4e51982d3088a0c0c1b187ef08c235e41d08363190a038c24587ea8c1b0d8c3f84445888a2582169ca330c1a0e2c5bd82d31575183655289608ba72dec592454b802e1eda259c53109661c4a255c38b06dd11763c987390f9d11160208a5114650e76531875115250c0e5bd8b14858f0d8c3d640c184a60302114c835011f023c4b08229070a0e744b08303070a0b1c4d08445095a1174254854a88bb1eb44b08023095628d2222c4ad0c7a18ea163c38506062584163845d008e25842228b0f162a2fec2d78599190e1832222c03b12c2111447a8b0d153e10442d887ed196a29d407d86608b630e2c028836e88bb011c55b8abb082204d45fd85af0b6216642e98c870fa600cc65a88f514b22a3407d8bd4858f258418183850d261fa439582c708b918361b187ee88bb0e2430642c78e56117401d80510c8a33ec32d80c715420a0416346458d7a2c3c53b864516991af6028838908b2162c46f80c71b1e104405d83e70d791cae1c488c88df33a1c3cc460d86c61dfa181c96106060e141cec047173628d2181c39d06050fce1c58366873b12b4454833d071618341b4430392c21a4c1c2803107161be418183890e56045c46f8d810c62184c1a083a11b2a0fcc218853f11c50c0e018839d06051cae018838b0712052c46f84111b02391431884410c26238c0d18c4f0862131419c81970e551be658584110712237a349c389113119162cc86928c7b008c1c488cb09571044255439d870a08841c48cb50982319c3c140af804a02ba114c08f12c208a4747863d13420e74508806f0f5918f64b08e8f1d0e18f432286f306c60fda379c4ad04a60b82322c9611d0e1eb231ec9611d0e12b431dc7d3129e3a022ebc8c9037629622cdce810f3912a600b82e0833f21dc73c8025033d107e0118a08845328e4047822912c2107c51d84a90b3632d43e98cfb0fd9166e2eb803b11ea18ec3d6836314ea166c54f463b93ba0d8c3cf45d7938a1f4c01988f514b22a342cdc23716a6333c6f344a992c20e2c25484e319f62574655894089c701441b444a992c212a42358a59007632ec25cccab121912a64b089dd0952111622c82b11b1e0fac2c5441f811e08a41c5833d083e111465a8368888b21dc4f9441f92c2023c4f08031008e2e6c222853f1622107c66683a1022e0d044a28af70c2111164b0844508362c72222c047173600c4603838f0e6204c4318862f0c262cec30e834106862cfc6948445036e2cbc31d84788953011c4d78b5319aa16ba114c22914710f960dd814c85a718342eb814c84530f9411484b9095227c429f87ed0b161f4a114c4b909520b4c4b08229044214fc50189910b3617c4508863d0b1629d2254c031072218c430984a885a730c41c582d309ae14fc16984c7088225841c5864509c606ec4648cfb11c1191602080bb18350b4e3d6853f12c20b4c32288f500762842322c9911406166c2f889f30c7b073c6f044e3957a2c5c22c829885a7008c4c885970c260b4c1a144b989c612e2262c4c514f60c5452a45f59192152e1b188e089c70884114833912c20e2c27184310a9629ec52a841b062a1be22a5c4c50df2104451a44e3870e22a225cc4550971135e3f881bb0efd12e661887ac88ab) (q (ReplayFast.packedGroup 6 0x2582178c2f103260cb65bd891c85e3064c02b80670696023c178832d12662e74484432d8066015c1a58067011e25840c388f5065e0eb40248bcd01c60ef41d88411070e0cb21d8c3950c6e18e42f885d507610ef64938b9d11f90ec634b88fa875b22045ce887a865f011c2fe8b9b065a0e1449a8b9d12150cb64988b9d120d077e5bd8a388327015c4b085cb00ae22a44b085c5076102e61c5848906dd015e0c3866f0326061c5fa80b9065a015c01c8bbe80af01041c886330b3212b4129838b0eca0534012877300ae25e40ef40b983260cb420f80b8865b064c256818717ea1bfa178c78d173a1e1a142c5f70d79085e5fa878883931cac3d44193830e04740c981b5990a28e20c9c187177e00745fa89a114121eb2078c0f1150102e60108041011a02e20c3c06f146503c65bd89b681730e442a486310c5e18cc329800d0c3a166468e8055017210e40da81870b121904335847909423a2c65483cd077901be07881c9060207240788193122a085c51c8b710402341c01d8dcd00de0cbc33a89a0842f2dc41008d070076373451c8217072218c431786330b8218740468c2b16c60bc419680410042339c6e786531a3a161c0e581dd030e0a12196c7990cca1e9a10bcd0713420cb410b87ad065a05542f2839083931cc4508419381e21cc40c98c4b1221064e078822116e203c468380f103260e2c65a863c832703c43988067069602bc64080e30c46088465a87a90792266c50b89ff12aa28740c9849b19e503c64f9891503920eb407843b1870e28d21d6c3ad14720cb410bc21711510eb62fe8963048728d41c28a3a83932dec12140f184861cc4033834b015e27cc48a8b7b13e203c40e44295823615b2078c0f10792078451c83910c62192451b8461140635e42988bc68393063404687a9143201040108391065a18c46e7865319ae00340e484370b1219ac23c424393e61e0439883b109220a5448888fb080a25841a6891d10fa090c1c4891e869b011c2fe8b9b123e0e1448c42958e920a544d042b7882e258214ac3910c6217046158b6305e2335c28d80f1011a00cc317861d0c6e17c42ed805d0c9207443df82b70c0217fc2e7860b052a258420b8e6f193e0e941d68d97069a11cc303429580ba176c01987bf02aa07843308aa104be308422e82948e931dc41c58749114a0cb41c48a1a8ee317f44b186b18446286a248c7b10ee2153c3cc83910c6217046158b6305e2335c28d80f1011a00ec31b858f0bb6017432481d10f7e1fa44b084171cde0e841d283ad1b1e110424884730d611fa61c8863100ba176c01d808d03a203c43df854f03c21e9a1d8c7810e621fa450883b1120600cc1c886310bb601740e886a109de00cc286890e876326841c8863101e2023401984ad0c6e163c2ed805d0c9207443df83b10066143450147e98a9e1ec43f487888d4300b4084820304ee1a843df47e98a9e1e641c8863101e2023401d84ad0a9e18dc2c785db00ba19240e887bf0fd20ec64b084171cde0e841d283ad1b1e1104752849108e60ec23f4c50d0f4d1efe101827718411ec61c5863d891218f23c0c78113e5143608d850c8ee721ec20f87728f031e0448a44fd89fa363a3c9c41f0ef91e06033834b015e1cc4508806f134200ec0f08075040203c404687ad1406073c5a682770eae165a1f1c1090a622f841b983e28d4f128c35347718f12107c47d47658f1a107c47f440583c21012332c5310ce913be01984ee8b9704b41eb44ef9816049403941b799862cfc69d8d2905ea06dc058813d0cca172a0c8c02500820d0c6b1800d032227d418f84ee83cb0e2c0f247319a8628ca37fc2530716144c3c4804710ee1edc1c8862f1676315437f472b8f662e743cc458180ce0d2c05785810e561ea4010899b141227ba395c067069602bc2378bcb0c461e2416287a68b031604464877f1172300c5a788988b030554395899b0f5227bc235858114351cae23787a5189a21dc1fd87138f6e1bfe1c287b08d7b13bc1c7465983a219646d38a048cb317c432c4693882e1112330c20704062a8232ec6370be207446f089fe8c97339c3d7464583ae35da31ec34b06d518ee1c289f68c1b1834526846b0f65183626487b30bca0e146df8a4887cb011c6888b2713ce38cc1fd838516410a3e1c5828e83ff08f40ff864085a7019c1a580af12c20f945d38cd1067a0b4a1f2c9cf0716053419e87bf0f0221dc1f287f48ba705343bb44ef804a34542774581899216046df82228b0317944cd457d8bca36fa2a5c8bf0f0a2d3444f4529829a22a2289c777029a1ea222ecb910d1e307c294444b8a6230145f043d189420f42179c7ff1345067620f8a788183247c65587b6815f08a405780c1106903864b080e1174e08a405780c10ec618cc2cc899112c1038611480af10d203066838a3312c20304070819d008e256c48d873913f21d44503419d833a011c5cd83631a8a088e1c28a14833b011c4ad8417044611841588d8f01c60e840ce8baf0a6216742894223974e011c3198599190e112c3d440e192c228cc060845d01c20d8c111875105e5088e5038223186103865d386330b3203844c887b281c32e9c31985990c62192420b84611b1e0e8473780e10a27132c39c89910f4d132e743878888bb28cc22e8960896b0e2c259caeb114111766a2872a87cb) (ReplayFast.packedGroup 6 0x1742ed80590006002c1d0894d033507fe1a5808f12c2019c05781910166067c52181d3008e3444541854f072207443fa86370afe17c46f08aa6833f02cc0cf41d381660644033834b011e02bc4b089e702ae27941c289e90bfa32cc4db8cb50f41055e0478bcf12c102f60238b9b1a22085a059c19100ce0d2c04780af12c2011c02b838d174e2e6c688862f0c3a34ec69484770476055c0e9825309ca02cc05e8aa1196a1f3a059c4e504a60d2c4b08067015e011c68880b3017b18bc59d8b3f026602f40ff8d9683a70d2c4b08067015e18dc11d85f1008e34440e98a79008e344401d81d11bc2293c3868a0a83a70d2c03380af0c6e08ec2f881d30c7502f631780fd1676105c16580bd11ed074e01d896103a237840e983850e1a2a7211dc0471a2226ac1c289a48323019c1a5808f015e25840238b9b1a22064411d82751cf22b1c1c28ac084eb3a0c4e3423b808e34445cd89a101d61ac210bc9e903930e144f2419180ce0d2c04780af008e34440c88a45033f023c0238961173613520c8c3910c622e4432480471a2225845cd80570d260ac408a8187954602ce1c28a9c811f015c087808f190202cc0cf82b10322061c5ce81c883ab042455041c980ae18143d1419f80ae043c1588191033b015c08782b119021224066819d1d06284a0cec0571d060ac44cd84490d9a1ea4084819e832312241c5834b00a20daa059c057021e023c64080b31486015c08782b1190228644ef803108a5061e08782b119022aea059c0b300ae043c15882f2816702cc0478187032239e402b810f056206741c8863117220be43d4819f81a227fa0cec057021e0ac455e41918166055411d89e0830f015c08782b102aa033c0c3819d033e06420cec057021e0ac40aa823b02aa1794685838f1b7e2b4c2038cf71595061e0ce819f030d067611d89ca816702cc264815500ae033c0c880570327043c1588a1083232d6430883fb01ad02ce4ec8057099205540678187021e0ac44e2408f80ae023c05981930321061e6268eab01ae1842047c193030e023c0e48a7102aa07540ce82a10721075611d89b88393064c0c38a71099205544da85e51b7e18ea0c9c193030d06de0ec86a68327107c4d041918c0a1e920c3c0570c0a1eb2098c3910c622e44023897907c5025e68887c4811f023c04b89f281af2cec30e81b6812f011c4bc8a3a811f023c04b80b38a9e318c4cb4097811e015c04b86050f6a015c302803b0a1a1e941c8863100ba176c3cc87af0f4e029e0e886a0812f023c02b860509120722047c097011e02cc53b803b0992015c0878155070a14340538a4113ba15f454240b3812e02cc51c4097811e1324098808f012e29842378a80812f023c2648047070a035c53e8a5b136e00942fb83fb071e2f141a18097032104c60c380d7143204c44d441879426268c098c0470509035e0288580811f015c087808f0076181406b87c30f82143405340d780ae023c30287b50167015c08786050076055428680a7148218344ee40a7807611642c5834909f213d41db408f80ae1814047802f1a360eac3d7408f8fb216043ea405781ae064c059818700ae115433789031cf224ba02bc1870166023c02b8193014e1e2400b8882814f12b41c5887f029a248c33789611d0e12a43c5408f81ae02cc0c3808f014e0e446738cd111fe3a1c3378960814f023c0c980b3030e019c1a582290cde029c488819f123d029e1a580670452061c337819301660e14481892f16b20fec48c408f808e064c0598057030e019c1a581d5042e25840478b9b072234441eb86310c5e327455c835112160bd4098805d0bb611dc053421797ea19bc3c38e790f19075602381930166015c0c380670696132410b8961011e2e6c1c883d70c6218bc64e8ab906a20bd4098805d0bb611dc48180a7967600b4224823d11ee179c05e827503aa173c0cd800b165e029a0c9c19301af341c06b4193851a0d2c033808f091216c40c9428d81ae02cc0c38cfd1239025e57880970b2a35ba0c9c0d7032632d4059894283271e24059c1931d0e02ca0c9c0d70166064c14682f1802e22a2146c15507161ddc0d8c38903761eda0c9c5cb016504865ce899681af015c4f940b3830e258433780b28173009433640b392c2061c5fa81e480af061c0c981b11bca24a406b805701720e444b08193051a00ec31b85f106223a345ee81c3046204844418049179a022403280b3165a1bea090c05712c2035c7438193069a0482146c4cb12c106c60c380b90de6035a090c78f06c62502072c1211799035e02b89611d0e061c06b8de501720e443178b3b00ae0394146890f01ae0e2c0d88aeb122106c648880b9072218dc2f8805712c22f7474681b10c62184c0178d57075e0e9c44183910c62184c1a1820b0c5e18745c888771a761b242938670851b02e41c8862f1676015c4b0872f01ae03941c588a915d62842072c9610996258439784ad04a60e2c28940d780ae258474380570696019c04780b912c2061c74189111d060e4431b858f0be218c42ed85c1172212b412983cf011a03942cd82070892074459886751bc2001424a825f06e612942768571061a0a3406b40b980ae11540c9832d05e2064c4a180570696019c047803b12c2061c47a80b9065e220c0248bcd070e038c49f84110762243a197c057069a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce055800307160d2c271802919b2083c3d48dbb140502ae18e8684812f1164627400393e6015c00180970156392c26e8e36815700ac75889a8812f000c0158ebc8007000c04b88470156025c05940bd9d2e0e3c31885a11a0229c2059ca71015f0e4431885a11a3d02ae04b89b5012e084c0558a7714ea00a422c8cd90402083c7268a548157025c52c40a78a2e020204bc057134202561028684811f103c5cc406f82162f22033c205005210545cc4057800620d2024cbbf002234cc612400b841627fa001c00300ae372c0018057022e2cf4005804900ae019c1a5806f0f6208a2037cbcb115101260018057022e0f5c09580db002232ea005c00312be015a001ca33000600e42f4800b009235144b0400b80de002c076800280df002c001804912c201bc6a289ef0ea21ce44ff40498092181403740498006341c04780490016000c5bd82d31431023e024800b000601bc0878c851a862862024c00b00ce0d2c02480e112c22a94741808f0f75012600580491d06023c4f7400d812a0032047c54f0f510126005806f179601241c886310c26313445240499796011c64e80491a86145a024c047193a033c0aa84c90092023c6df80d7070a18446268a5c811f18c43098c4d13dd0126023823504660e44318862f0c66184c59d861d0b32313403f8d3b1a521ea4058802101ae35440db84968017002c0ef80028017000c0058049072218c4324896117221a4c0378739011e025c25088a3092e0e1c54e4097872218c4324804912c22e443498739012e0e245054097809225841c886310c922e4434987391185023e001873900ce0d2c05783910c5e187459d896117f637540c340498c0a015a005c00b072218c4324896117221a4c001806f0e722a943d3400b8006341c0018295001601bc5e5808f0eee0e44317861d1baa1e9c084853100921c4a047c54f0ca600846e7848d053a228202cc3db0e9501261e18409170a36fa005c05700ce0d2c0578bcb1152002c001805700ce0d2c057810f0369002e02b8067069602bc0878e270402000c14a89f30262280a001c0030016012406a808e8093000c00588ab011e29c4618820100ae2f3408a8bcb12c20164024800b0cb1023e00580490c960166001805700ce0d2c0578bcb001622aa024c9d90017000c02b800b00b2012404b8489011e258420b8ba70c6218cc30985991c6616e40b5877d196a034444e88cf07c22302047c0970912012402c800b0006015c5e5810f011e320402880d1019a22740ce81d50d99025e02480590016000c02b8067069602bc0878bcd011f015c0878c811796023c4678785189a186c30a859d0c6635bc1c78dbf016e101c20a8096811f39e4047409782f6060c0a2833111dd023e02b8bcb1149012602c800b0006015c0248961174e18c430980a7002e025a024cbcb00910166005800300ae016404787b10c0a25845d386310c2638cc05589ef0c62184c719803315761c3432e40ab974e18c43098e33016627ba047c057011e18144b08ba70c62184c626899a814f313444a408f80ae023c5e58961012f2a946a2879c811f22544e7877480b3015c033834b015e181402c805700ce0d2c0578bcb0016000c0478581119e300c2a5408f811e39e445b408f9cf21e4a02cc05700ce0d2c0578bcb0016000c024cd431129002e001805700b2023c055804904a6002c4b08ba70c6616642dc8097196a159204bc057001625845d386330b3216e424240498156023c02c803b0006015c04b860512c22e9c31886370c7219242f885d5014e1c3405e838718622f3410089f301c6012420b80cf0716074434b825f04b22a7418c823109163884216808909d60bac06c86f4817b22e402b803b0e1a18144b08ba70c6e17c40e88de11185029e1e388e2812f02ac0478059091200ec0018057069602f44b08ba70c6218dc319805d0bb617c42cc85b9014e1ed438680fd14aa040c13b802d07121f1404b8475000e02a41d08d8f0876118c140874481fb00ec38681d11bc21e9a053c03b0d5e1de4053877a817b02ac02c800300ae2f2c3bb8d13004602f42a4838513f902f62dc80230b3215243198dbf117902ae02b800300b2023c05e8961082e0e2c4488387015502f65e58605113e1dd4625854f1125023e02c800300ae0e4431886491722002c4b08417088a023c67380b3017a139436988a2817b339c25687a5078e2282059c449082e0e4431b858f0be218c45c8820703a21a3c07e86751662097c24a8ceb0a5e14942518317074a164c281408f800612b402b808f078e2262047c05700161be44b0405980ae019c1a580af0017043c158400380ce0d2c0478961015e0644001800b02ae01640598cb5017a066c6598b9d0fa9066e56389cf0fe902ce03d85f9173a296c2fe8ac680b3019c1a5808f015e06440018961001602cc02c415787ca2b12059c047173a0e145cd8ac080b30d2c047896100ce02bc0c880030016055c0e4400b808e344402c800b073a32d45684059974e18bc59d86310c26011c688807b0016016471983c480b335144e5400b974e18c430980471736002c719822280172e9c3188613008e2e6c1c28c4d1391000e0c880670696023c0578961008e015c01d80b303a6067c52181ff09ca32d403880e3000634443fa4003805a011c65989bf0176075c553859704ee) (ReplayFast.packedGroup 6 0xacc2a685bd03d5004e51e804f0166151c0d886870026199c16c8e1501b1004e009803d009e02cc2a3801b0362092c343823d055203e403281ed169103e6027801b08b602cc2a38a5501f208ac09f82bf0581004e01e845b009e02cc2a381b10d0e0b2c33382d90026036614283e90dee280a01ec04f0166151c29d801b0362092c3438371007a119c32f828d07d60f9c1428a7b03fa199c14482ab035603620fec06503060aec0fe42cb802608f200dc04f003618ac3338cf88543007c01587d08037086c648801b0436370c648837080370dc400d836685271a1c15041a5968a315c2a6408580be10ac04241a1882a103c560404f834a013a0b9c00d1401019636f86fb04aa1bb2027c0b3009e0474642404f809e119c25f404f86ce0a4c05984c306e2013c01a81a100ca05cc0bb83f08343068425f401b8642013c00d86b285270a4c2618201058f28c450e8e4b10e50a4e149823a83d72f640f542a188560a1214ec00d16022bfc2fe88da85272dac25f428f846e1bb2143c55d0aae0a1c26c8508851b361432f42858e121c5c2b4871a80b3094c02c4049821e0122139cb6b04e5000e0c6800284930924399427597d21cd2009cc69169207b4009426982161942007c0350b7a153400782b500c9099e00781ea844b213454b8c591515069622d84be825f0894133826908322602061c0c3119625d409689308187055c445812f1101006e061801b034a2ce2139c5bd0776004a112c225081a260a134c413081625fa133c41b1326103c4c74261955e102c55842458e2e1c6c2b1871884871d6c3ac85670e9d08fe48c8a3f058a285211ec6fb0e2e15ac38d423b8e321c5c2b886fa845316ac41a421384261c220e4c86703922aca112c9d71315056e226815a844701e4695421780420f2a109cbb108120c6a0ffc561085506562088960813b02740ca41f183c620220f2c5f7071d078e01f85f71b7d056e0ad8bda83ab083c5cc41d38062391207cc0f914c9066e4ce819b1061072657a8aff1abe2be20e0c80d10022014405880f006206de2268e2f078106d60da8721171e26820dac823173a21b20d8c381033d02ce02f80b2834f042c6c1408f8056023c571419f81f2287a0cec2051731066e1078a00832303e4182418b8816061e1e18d22830b0a0427f84630d8d05be0898c24827f1444089813f097d05ae03d80be82b7177c35a4157826a17aa09fc5450a7609cc5e8413d8eae17ba098c4bf02de0fb2081c11b190103e60068a2680af26b455d404b98fa30aa01bc0370f55010644c8203118500de5ca8a6d03ae26ca006c04b000600dc230805701f2007c0208003009600f40d38bf1072233640e186310c6608040d48599030a003201bc34b006e12aa006c00d00a9040675887b481f300dc3d640ef97e2015a025c1e5006f03bc0238101006e000c02b83911ab60d44318823108e2168407c896119a6079c01a820104ce0cac1908c1900960702077c2f1006f27cc02b803701c3009c7584037806e28e206ecac302162a42036c3a907a6038201bc06d0992000c1c5834b01de04c406e80370696000c2648102826304c402b80270006119c70c8cd8826303bc50880570223009c2c68e0119b1040e06e83f281df040402b81071465037610d801703ce00d422d862b165606a406e845f0cce062c134848704a2127c14382a9086a142a036c06d1472000c648800307160d2c19b406d822228e403680ef0006011c23384bf0a76000c06c847106a103be098813f00ae041c728406d8006015c077815700da040c0828a548207000c02b80ef08ce04f40ab8103004e3362036c00300ae03bc233813d02ae29e4081806c82af119c288413d800614441c48057197e04065f7805681df03bc0018057027a04c4081810112c201b4071892d02ae23b408588c682af197c0a08089128e0cec652410180da040407f8aa6827b04c41c4813f027a015a09fc00300ae24f42ac413d91ba042c4614131800608942ac41119422044451c40ef81de27f2088c05700060a3c22d8e191c95040e1048a0a81df0e2445c40d988d200f41a4843f19e9035620483dc806f00dc1b7401980220062055cd410c3d02566778d7e8007015c4d08003012a075c0d340958006035404a80d9005234344b083cf071602ac0818201041e280c07781110d1616843188385071e1b5402f4111864a1eb448a8e31022209b40f881e3048a0a4c59c813e820726540148b990812090a06cc0d9012903f611e85cd0279035651980ab012a391c06a40ef932a28ea04ac09513e503b663d89ee81c30e8c1a740a9811a03bc05440c597a20f9c0088348816710ac384400380ae000c12980b3018a00ac076843301c103b60768ce101da000c1c580b3017e1c840aa81b081db25840708d650a6e02cc2db80e3000602fc06280ed14060c945198b81195a101c75f891481db0314501858d1471038600180b30e421eb2059c0b31341035e00b8898816728dc05980d714220384001815b058d038651982c707220a842f240d7816600a400180d91466340c4b086850402083c501832501ae09c206cc2611151035e0e18dce816728dc05989610006035c0ad82c71421035e4b080d7071217d4670877e81af2584129838b01ae175c55e40d786c6338426b40b3946e000c05580b3047e0356342820f1405)) (q (ReplayFast.packedGroup 6 0x18c431b862f0c92184c2f886810caa2cec3138335099e32f46098b5118f210dc1b9813b02720004022840300de2e7425d847b0cd219ac32180850f961814495406f80de37ac48286050f4101be3cd860511f9019e11b855100ce12ec11b8a8f0a2a36fc493862f0c0a2cec60987c680cf103c4e389bb1b7e09946f5405f802622840098561001e00c401e8997081e06c402f83930c5e189c60880810f4a1814486405f881e296c6df862f1676189c60889230c0a1eec01f80a6807b06c451d4031807a21ac0098561001e00c401e81b1162227dc4568561036208dc4d2820518f613cc2d385f1094e096c04985730a8e092c3a0403d8062158400780130362103c02f806700d601bc01e409f8eb6120c3a7406f881e13cc1e78155046e00340378b9d09760e4c31b862f0d022cec19a8c0118262d4463c84370ec6011423d86630b92043404f885106ba213204fc11f04961c8a037c40f09e620ba035c01313e5019e0d880130ac2003c018805f136a208c448840f072618bc59d86310b4208dc5a88691000208046f884c10d3e1aaa02fc9ab081e29e42798870806315840078013006226944fb883900ce28fa018c40f002601bc01888a1007b13cc401403180de017c01881b700261584007806b0aa2103c01e8237033a00341c986310c6e18bc32486130be21a0459d8627066a300465e8b51086e0dcc09d8139008a100c23d86690cd6190c41b8085801a0e6406a83450a4611042fd84c704020a5a01ec06f00be00c40098561001e01ac2a8840f036220ac6c18b9901c60804377855b007901be2b0800f1122004c2b0800f00be01ac20789b5072618bc59d8b510002206c2078b990192103c6e0406b836227840d888710062103c0ce8a7880bf06842b0800f072618c42d0899b002603b44174013802633f4640822101c6017c5078a2b14520f0c20583de80bf004c2b081b104420bfc640810f020633f4007806b00de017c11f8a9c80bf15840d8822105fe32040718cfd081e017c2078085031623b2042c221196a02043fa83c307bd020601f81e480df285471c8a1a80d7038c2b08a0300de0584071840f010215443ad873b02ea1d4c03582cf0eb902060c589e880df271c4e483c312a9004e41a8013144d013e0d88aee805309dc29b85dd0009004e0278489017e28540d880131c8e1584007840f010a103c55e855100de00a420782db1731013e0d880131c8e1584007804f06e2020454e89a5041e1a12040c40f0056391c0408e531731013e50a804f1c8e103c042c085010200a40ea8a92810b272c040c5510109013e02787d711962b2463189c8809f103c723804f0aa2020401481d50f8e23046318a908103103c037c9bb0f3a007c1c88d83173218dc16882cd0e1d013e3ed88d11396318c5674013802620cc0098ae9002601bc0278a9b01022b9a042c0b30e35020601580f880df004c2b0800f155e270c027806f1535004e00981b101020212035c73b04e201ac3a94085816621ac71c88708103004c2b0800f0362013c0598081153a02140158a3f082a069a042c1a1158227240838084810338e40408b0913c2027c50140b38ac2120c2ab86871c1a303426c823b171a09ba040cac713962a4c037c5370b4a01ba027c0130ac236ec027406b859209ec3a34013944e004c2448561001e06c40358081017e1dac41c81f1106d027e1078d5e8103020405f8761104e209401284971a36160c7144081817e20a2035c00d0ac2003c0d881a1016602e41c986310c6e18bc32486551676189c04f806b109621643b3880510b614b41e1803f0aa21a7406a85750aee0204201813b02720e6414d8239193101ae1c986310b4200a416d806a81732b2c5498ac70fb6217c4e5852d0216008c16a40b3905e06c42b0800f0342266c10f80291b06038c2ad81a10ac2286c50a805f8aa200f6215875a80271584007804f00260c2c01e85610362017c05c80b30ac227741ca86310c6e18cc2d086130caa166406c81c1103a1d844148827104a00946a88e290aa214b4247857481b335b42db847d0402110426385230aee036408589e50aa227a206cca9d0aa2270205cc56100be02e41c986310c92027c06c80858052360a009c561009e003c009803d953600f406e80850f5503e6085852d0c050376557885504c22ac429683c3054209a201ec1c913ba083c43340138ac206c4009803d047502ce01880dd072618c43098c3b01661db206ec031155202fa05cc56100be0e4c31886330b4219242cc809f01b200a429b80b90f8e354446040d98382217463187668173037429b81d70f8d027e4dd89c9138e01bc40f401383621584143800f00be004c2b08e0e802715840094085933e02e4453404f809e027c19281b10d0e0212059c9dd017e070443c81e310e9027e192821f009e06c40d2405f8fe60684207841511d2279405c8b1e809f06c402784830a1e0912027c23b03620a1c02f8012803708ec2418244802710ac121400f96f6003c009801b013e28c200dc01b001e013c0598547045229ec00981b1058e0d5c14e8ae2813f00340a9400f809e03e4009800f03621a1c06c8667050a0f9c1f486cf0de2027c38240f9809e004c00781b1052503660d8804f0d0e004c007823c807b1a1c11e400f807a003c0f78b4918d2099a007cb45001d00f601a845b097a) (q (ReplayFast.packedGroup 6 0x4343d686250722025448f410d884e0e443178b3b0f5a00946e88a2f007e032434e81c3016e3274220812b04620c240be40df944e029c1c886310c2628dc5b287ac81bb053403280dc814f029c29440b99cf2225a053ca3501b205340478bf51b960372047ca27029a3aec4048a35144e023c0538ebb01720e4c3178b3b1032388c3b140a7944e05340478a35014e202401584e908222232053ca27011e28d405380c506ba205c086883a814f083401581951731023e513808f1d762102047c08f01b2029c06f408f944e036451a80df09ee21cc006820d1c3e023c1ae8b1881bf183c1174065829a32ec01c8cbb022e004403b80df01b60a2c09f829103ee08b416b824700c904fe0a882fd181204fa0a4c4a10e0d04fe1838064812304742138d951c5614f40488bd081b3013c06c8abb01b22c1c51a8eab15da036606c812f809e284206cc12f029a289c51a813f0292237400687af004a032401f86251ba2110464e8a450386095451080d9148e08c423f849f0612134c2bc874e82931ebc01281491b5a23aa0a4c333148104fe006813f06ba288209fce83148104be7578a26821b2f9c5cd410b9d1e289a081c6570c9a3132018c031182503e6006885281e7003456f404f9472013c0cf40ed93b21124582404f86ae289c02780e9801a287a06ec15702961b5a061c2071bbd013e1aa804f03f21b7c044cb950f6607443cc404f818600ec513838301ba022402740dd818619bc0618a27146a03641c986311722192414a8a0314663a9c172844a81b3102451940d583a211240cc40c38186289a062c00d10c1030e07088348173104440c40b381f61c72053c427023e0ca42a18ec50306161415a80ca81330eac2738c4c81272fa475440058bc20012044ccbb010b052c0cb86d680d7081c228808280c308dc75b405f801a2b6a027c42d0425010e10684a1046e0ffc2d48b510d122d4c65e8297099a06cc6da804305ee311a018c5b505b9006e2b0801b03621a1c71c800d0ac201ac00d805f010a0184027840f036200c41f3865f06aa274443184f314d1021604284bd16e1021601d834907ce10aa030c05f0ac210c402f81b10ac2006c343806b03fe15141f483e70a0e197c04c401b80d6162c0d885610126006a027c40f0ac2013c2188708809f013c207806b0ac206c4030855101121164042875b014e07fc2a283e907ce1c94062865f057e0a04501874d05861d1a053c58b00d5022603085510111024e2b084f0811315840d880890d0e1c6a044c1b10ac2022438d848304750226143871a80c301ac625840f03620034044848900c20804049835510c50226044820100d6312c20781b110e2024e1c986310b42334a044c06b1896013c207856103620bfc04480a70a8a324404983e90a0e0266367823d02ee356436080990de1024e6258092814f06c4035840f009e312c2b085590856024e38087368113131c23387010dcd0216343858a80c300340358c4b009e103c0d8805f03fe01841b18459098e0f9c32f83550336218c31f8b9880c306c458b404f809e15840d8821f05fe103c018843100c101ae0448a2b014e01ac2b08013012602cc20d808481270224515806b014e004c2b08093013f0ce426286fa8127022405380b30a8e02e475686310b42184c04f883880d702240098561016601ac11080c31302024c54e83151a12260454e80fb196a1f9405d81b115f624e406a8163130204b446c81bb07062b5a06ac5d100ba1b0c68389d4818701ac05982210112029c6848cb51c8e2a7418a80fb0836003475686390baa05a40b380bb0f221f8409683830f0502e60448ab680d7022457480b30112004c2b080c3014e01ac54e80fb017103260128e288173022405380b301861584009806b153a035442d80ff0171030e0448013130e032454e80c301aa03fc074881481ab21ac015891681870c5420d885b01e6245c756801f0c721f5c2ea80170186397a064ce47016501862a3856107da018415782428173009c48b40b380261584097842f0e11029e009898701130224513408588620b7c042409f805635b42db820101c63814263409388620b7a044c0130ac210c402f4085867213143a7406b88622c8a02fc40f0e11004e51a80130ac206c4035805f1d6902060068a0c80d738e401e404f807a15442b081b1009d017e2ae8e0d02920222027c5bb1c1a1c6a018c03d081e15442b081b10856027c3ad830b0d0e2e4c2804013806228ac018801300be013c03585510dc615840d8862315360c4c0408e0d049e1d4a040c74309061cf202fc031114e00c4027806b00be020441982370aa22ed41028c7b16d21c2c2d3859f039a07142f886811676096c19a84cf197a0c3c21b847b0272311a040c561001e267a02fc031141d013e0278031806222b402f81b1002600c4588806f846e019e12586ec80bf004c539803180621584007840f007a017c5fa862300ce01bc4518313072618dc2f888910406097c0e7877680df188c5fa811d081e08dc03783930c6e18bc2f88b3b197a31e40958081062612ec12d87870402088a040cbf50f4d01be6c48c1280cf004c45080130ac2003c018805f00ce2fd4207899701021e92033c01313dd017e01e80310ac2003c02f80670c46154420783930c6e19544518deb1155019e2a8840f046e003431180670726) (ReplayFast.packedGroup 6 0x174483401b80f2005400c801b000901fe08b8de30022036c5e8812b07e2101c678401b8116087410c8961004a0cf408e801b00920d0c501808d08a201fc587408d93b6034c481408b919a258203fc0d3128501e645480050032005403f808b04422584046811700f2036c09580bb05590236655891480ff001400c801500fe022c00c8005070a009404683410742263405d8cab1b1a3a644a2408d8c22186c30a8b3b0b3a18cc34e8c8d02ba263203fc07f1471022e67e811d16b6108403b8b9f074208042918bc50c32184c33c808b070a22cc74488b0811700940264015800a20d405f8489002901fe1c8862f167600946d68e79007e0c0c3968c9d10261a7202fc33d07163ad202ec45116b206243088615167618cc2af401b804a185430986330a72013200cca3308de001200ac33d07160dc2002c9f30f5a01fc00a800500ba020400c800d0712234a00cc0df0cde258401d865b001a031c00c8117185e006c05d89cd01662a5202ec381000b0014074401b85020ecc27e40058706005403f80051422037c00688d30cde258401d8cbb003300346558936800b005403f8a11000a006400d805d00be0bbc471405f80762efc4718221111a02ec02f841b18da239a02fc89101fa22ba02eccfb11c5006e00d8d07007601744ae80bb00be01c6655890280bf008c614812d122901765df8727004232342cb805d185204ac32d8aa100be045c06d808b014226a202fcd871851006e01d8bbf003600ec5df811701c623e41bf808d07aa261a00dc07112d100666258a42800b00ec1bf801b06aa001402f80970432378c00c405f8076017c10c8de3015a237c2df888280bf128432d80af072218c45c8805e815f00fc5cd8b0d18c6276a002c03b177e263401d8bbf0cb6128400282191bc623e41c8862f167622346bf898680370d5400d40ad81ea0e4204bc8e5162e318c4f0405f91c2280c44c82111661001602f88871112223c13b8211166211240eb800480bf008417d8dd080372dc41008219003623b40e389e880370e443188b9101da07d200cc9451956239200ac0ad142201fc077813901be031400a8961012a0e2c22b4015871600541c3836f001a025c56d800d0716006c5714015801a2b841c5836f002a11840f48d79003202ba00ac387001a017c5118bbd0b4218c456f84a10726101c00a86cb126d00660898ea30282372408c80191b6e053c0bc4139870603ba07eccff09bd03be4548835007e007c66c8dd1193a080466440af9aca37dc351407f93e61eb4508807f01d20e0c45480af01de078409f896081df03a405780ef16e208041c8863117220f4207ac6330b3226fa077cb71189608641aa80ee815f02bc41a40ef9496318c4d4407f80fe0e0c074407f942201fc45440ad871606c203fc14501de055403f8a3706aa03a203fc01f007e0e446a780ad0c5e374459d81cb03ba01fc09d81391bf502b600f803f0722353c318862f145e37442d08b3b039603d403f82f5015a03f2077c0ef1069051607788a9015e206409fc021082e02ec6c640ef8562038c5b88219115203bc50f8355146e318c4d0413d8442049403b4131821e051469780da825f1aa4501410b902208dc33d85f317b903ce10181d104ee04f412c406580860192047c3bf072101ae5fa883480cf0eac375404f80d62732021c5a70086167a009c9f300260d5c0334013811e06c40278013070e092c454828f1475019e0338a65001a29ac033c08f144e019c1c3804f00360e1c02f406780ce042c5134067836201ec513800d15c208dc0d88066811f06440474093801a2082047c0931432013c04781310126289c079835d025d024e047804f012604c65fa85611b8a10f429587188127289c049808106ba033413a87108127029c049408f93e6023c51c412f93be2e7458a410d9b362f6a085c00d11a5013e027837f033d023e513808f10ae0314741835d10d903861ae80de811f0384513404f811e18145fa8a27009e0d5c5198a11146a2454204829f01bb0e0c454404f809e06c4513808f01ba0d8c0198bf501222dec5e6811b030a02540b98a1f134228dc13b84750e890376513808f179a046c0718bf50c0a037406fc00d15b1037606e8a9d0812243c75989fe81bb284411f8409030d03660068862812b0034570408f8322023a048c43b0902136c1a4408f906a013c5138091012a29ec52c80d9084e14fc4ab811f011e1bbc1008c3d132d0366539895314e10256513809106ba00345568a27009e024404a800d06ba03645714095801a0d74571802b001a3364714820104120d742208d9904490246750804f012a024453d84270a6a2962048ca27012a03745088a35009e122400681b101be003c4738b1d13c608dc1028c7b09e62da42d3859f039a07142f886811676096c65e82ed07f20ff409c809081bf109c29f89571c56038c08f80df1186082409840df8b6e167c346891481bb289c04a8a11009e036458c8b9d001e278a06cc4270a69025604a8a34814f00345eb4095944e0fd451940918bf61644268866b0645023e29f8b7e809f013c4f940438be21a0459d8042809f013c0974065841a334a027ca39144e053406c808f014e013c032814d116a109c2e980251a360e8468c406580ca0212027ca3d01b2023c51a8a27014e037408e810b1bb2013c06f809101d2)))) (q (q (ReplayFast.packedGroup 6 0x25b200dc00314d5005e65a836c801f187c226800e802b2fd41b6400f8c260d12006c3611425002e3d7814713450016001886517ea25f2001c005014e000c005857b0019002e005800f009e00141c58aeb1069003e1c580151d42002c00788af173a2242006c38b000a094c0214003801a005c00d8003007a00ac05e403d802e006c007800507160164259803c8007006c00b800300ba044401e405d80b2006c00b800f096a001202cc01b002e003c002805102420fda01ec017108d006e00a8a59002f00340078005002e016400d803d0a3a22aa02cc005000632d400b800d001e006c02e821b1012023c5f9854701fe230a006c38b000a0164006405d800a000c65a81b480b3001400b804f801e22a200dc005002e013c007c38b036228ec00d800f02aa0164005802b00ba0e447148d1b19b218c431b862f088208042d085f1167616dc071806101ce01ac11b8cbd0256056412e81c316dd01ae00a897080c3055400181231c9a14fc04f405980ba000c5bd801b00f60e2c0d8824b051e211c00dc03d001619dc007c96100c2003c62c800f00060e2c002801300ba086c0f38cf300b23702007c00f0056000c1c580050026017410d81e719e606c44c2803500f609cc05f8e29088206a40df871504f9003e00d838b00f6000c002801300ba086c0f38cf3001d006e00a801b15690186001805d16f620d202ec9a100160014053805c807b00f4002405d973a28da00dc4210036002a01ec16d000728e400280e90006002c1ae89a680070014053803d0006002c0308a371b0218c43098d66807b000c0058835007a341c02e8e8300c227745f481d312cd01867418b0c80bf04dc620405d80ba00140198dcd17ea280c0818a3280bb292422380050066373454e8bf5013228fa02dc5db01a9000e001800b007a351402d403d8716010c002400d802625b2001c8351a0e001441a805d06ba002c001805f12c2018415b80eb000a01ac50180d1001a00f2035c5311a6d0186070800480bf001441a80330016373402f8a0317be268202fc00500ba0d7400180de801b0ba4006890080bb002c0018a33002a03345f483b507561c0a02dc0031465016600a8abe809f00544644003870a000a005c0151421000e035800300b628ec1c5800b029a27cc02e88a8801700541c388c9009e01b402f8015046e002c02c807880173794005404f809e03940024059802a0014030835d080239f42468a16809f0e2c02c814d009e27cc454823713da39e4002835d13b9013e006807f01720034027407f801a39e44d84059800a01641ae806c80c308dc03086830d0217cc2da863704b632f40af839280f300544b9405f802a296202cc05f070e005402c8079119208dc00a8391080239f433e8637091a17c45ee8a9080f3005412480831115017e00a8a55135e124c52f405b800a01e41ae88710716000c02d814d00fe200c11b89ed00bd01fe741884880f3000c00a838b01b200344228853029a0174403405f80ba2122001c005000620d4019865a80070014001883500660d7403a8d070402017c03c8e83149901e600a8a1a80bf005403c87350801000e0018d070189000e001806d012a00140198075040200340b2899c8007000c02f80930422059406c407997d21002036c015010101ae035800480bf005407c405b802a215a021c01312c100f606b800480072074001884c802b003450f8357000b1eb40748015000a00f410b80dc80832e544ee80c311c100f651b803d01d100860ed8020807b0d5400a8a108043008418f40198406377a00ac03d0f5a0064020838b004a00541c882530c62053468d8b910742010c036805b022e399c03b852304023a2202dc38b002a094c020814d008612841c8862f0c4a0cf443e8ca9115a0dfc1b440438716094c0a6862511c5006602d804107160064129814d00861dbc3af805d846e27b4006839112f22d0433e8637000201143408e291a361a2422784431b660e6c607404380820e2c00c8253029a016c015805d1b3a010c3bf405d80821ed402dc05b00820e2c00a86250722094c318814d0b421bf4404405b8082006402d805d0ed60f3c0aa802b00be01e410684a11b3a13a432785a70b3e1a0459d8689050632f203cc0410f69017e020838b04a6174a02ec6250716094c0a688090c4a00941c58253029a3ac4458405b8082006402d876b0082006402d802b0082040202dc0250c4a0e4431885a11a360e2c129814d101236744d640418f5a03a401e805f00ba005431280c908820e0c02086d91005010603c8b7b070600543128041072218cc2cc86310bb6009468d86251122073c529805b0012027203cc383002a189402e880280db00943128d1b075622aa02fc46f1465017602e8015004a0e4466c86310402082409185471405017602e803d871600f202ec38b002a009419e839119b2032468d8631040a1684351805d09120dc202ec06d1465006e24e8d6280331eb400ac9f3000a017c4548079002a0064002801b00ba00fc5cd8221004a02ec6558d8d0312101c20d844105be0a6403f894a80bb088402e807f03462c8c30a84070c660e3a02eccfd1c8e23e44c380d312dd006e03c80150032001400d808b04320172045c03f1736017401c8de3195624fa02ec03f1736009405d89bf195636342cb84070c260d041d08d951292) (q (ReplayFast.packedGroup 6 0x12451d408d86c21eb2042c1151799006e00d817e8107076c316827f074234146fb407f92da0ccc4c44025804a36742d185990b3e187459d820d007e1c2c6618d29046a08cc058820d18ba316c4bb8d5309320764258407986b6005a03ac547023e37ba039c27f17d6169c24689588037006c0c1401f803e1a6c0ed8be51aa101c609388f880df015c35d4045894208dc188820b0a822f746f685ef0bda04d40998b91167618a425b87b903ea2d4475b8689088601147048bc308f501b6125871e80d735b42cf8999134a364447d406198e20a0427f8d8e80b7335c2d68c9480ab08dc02a4053996a36f201ac07b0436079c7188dc304d60cac19081e7043600d4029846480b3011c61a4055972a1b72029c1bd04a1013e11b84a10d1212dc14b825b1a2e1824705404986f606c2017c02f13f5008e25080228073007c6168b4a80471764662401b816e04ac00f8c28801f0d6c009400b822610946f78d051b4615141dc84e1175611b46ae4009800a20d400080090016005c00789a113e61eb4001c0bb0005003e1af8072801b0f6451c400b802e05541bc8084801300041b280168007008c01f81cf00a5000600188a9146e341c00080091bca00e4007800d022e378c6428201001500366f28d070035002e006800b068e1fba00dc00f00361eb4020c0250d29002e11b800b06661f2200dc4b90f79003e3e98a59151a304c0ed823706221ab2006ca7709422ddc3d2400180123794683801718622dec1ad8201000229d456e804f153d00060068a110bfa000456f400b84162f747318d2680133794004800f00360d4c00582370082304c2d985f100922a7c177804f8a822c52024cde515320bbc5ee8ae4808337943e687e305de15043fe401b80d60ac408b8054801f1324007825300dd003e004800f1a0e0d4c3de8cb314c9003e00d8009185e045c007400b9a0e27e2004c3571bca00241b0808b00b6150417780808013341c4f940039152002c0048a3700060104024846b0f59012652c87bd113605c40eb8db114ca0dfc53940418f3e27144da8b95004a0c7a00ec9df0f3e271419989b48013002c00e800918620d6c1008a37008227cc11b81d1054a287a004c00300ba00cc47a808b00360054030823703a2080c6f389650bde00242ed8b46803b002c740400d94ee29641938a64800700ec00e800d11ea000c1a9804913ba29d43f68a9f046e073c60983110406095a024c8f50082012411b804f068e05c41018a94809f1f243ee831104063532024c7bd02e22992020c9b50bfa2732001c1f90992000c125808d0db9003600e804906a6003453a8b1500821fb2006c04f00b200340e887ef15be008c5a5405994ee1ef40a38a64809f13244da879f13be1b94052404983f2000c36f401d86c200ec17088f5003a022c00d805d046e0744101896501f6001c079401d86c20052005c00b115232d40aa8221189601241bc807300ea007402c8197146e19143d64049989632d41b8400f80da32ac027400b809201c444c800f1a661dfc46488e311862384011800a801f2264038800f0efe238c4708353028e234a038c25300a200cc03a8201001e0d6c1b0894f0aca0fdc19388d28093012403880cd00e6016451b8155018e01e422487ad01761afa03cc94319561fba039cd33048101c600b803b06a632ec02c8a3714721eb40a38a1e80b301c43cf4055995601e2024c03300ea080400b835b06c228e451b8a11064e287a021c42315e5004611b8b53195e274a000c4a10ed22d7c000884f0ce500360e88207001a0004153400d83a208dc1038042801708445c140059466258400584c9000a20d408e800d084a01cc59e835906f219bc4668011009233f44ab862302de0fbc6f784f9097a1fec1dc84e100aa05fc04a818280ab0a242438b55093d0126337811d06f22cf402480551172226447184a117ee232202ac8cd04020474039801d084a01fc11b8059007e304c2d7859900aa02dc0bd818302560c2c6f64059823a2334100866f167a1e7c3e980590fdd01fe08e837900922334100866f167a26d44f789fb00b312846fc84fa809319bc212811d1a66012404b8128801b003c08e804f001a33f4642809300350036027811d0cde2efc4668b3d003a0804049800d0106016403f808f1ced00365df801d023a2cf43378d330116018400a800d0101025e08e8331016a05fc04acec51742032a049c46b002900de7158d050a8a0ee41cf816e8007000c01b408f80061b6a046c0030dc5022e0018a9a8107000c537408180062bb203fc00314ad01e6001893a80db000c489406b80061f9a030c003141d01760018a2c80b7000c56a4059800626ca00ac003133d003e00188d6801b11441088e76800b0d94002400b802a005c0068869160a0ddc005800f0fbe23540108a66801f016c538400b86da341c6258ad900162c1a006c015160a005c02c8c3106b600541b0800d15b2080400a800f00b717f4455400f802a296c0078327150100361ad8a21196a30c4100800d064e290a02cc869002b258400b883506ee0052017c447005d013e00187aa80870a9c12c800900b617ba017cb650c3219e46fc8cb68057046c03b40178006289a00ac66f0029003e015833d095a21a400b88bb14fe25c40788dd5005e003a00bc33d002d00f60018ae6805720d419e8017002a) (ReplayFast.packedGroup 6 0x3c0aa807b018e006c003892f124a1e3c1d580bb046e01b2003c01b001e010c683812d003a001c01f8c6b005e1ef200ec505001d006e00880490026003c01287f10bc62512008c049002e010c007801316f60d7c683835306c2006c00e8039128224dc0088924803b0304007401b9636007c3f7401380262844024801706be28dc0078a3b06a60d8450f8cb30f59004e02187390092010c68380130033003c51c8a3b1406042c4f94013867a0f3c1da80490086341c007815500f6089c6188a3b049627cc3d680c7046e00a2007c961002e003c1af8013011e28e4021801716f6188c1bc8019122a280c4d08a11146a00b413b83ab007900660218623099201ec0878c81049627cc501823702121b12007c00f146d004e047804312c2004c00c8031003619fc01987ac8037004c00d80190062003c00b8d350f91006600d80130086005c4b0800f07920f0c00c83d9182616b42d98b910be21a04027820100ee2de408d89bc8033006430281310fd5006e00988110ce62cec6098017001e1e543d6401992820d943c740138086005c4b0800f0026006450189f31a0e27741bc89db006a0d7c4e240198eaa376c4da40138086258400c801314061d540f08a588027258400c801b0942005c007801d01ee004c1bc805f156d0076497835f1281006e0c98042803300645ef8a028033010c3aa89f2801f005c0078019003a006c1e18379130d006e0078019003a011c00d802712e6005c0d783610f2d0076047802b0086011c024882d0c3e2e4401d853114061d540f0804b003900ee2508489196e12dc1008b7116f209d2015c02b0086005c0238605011e33041e48361125d00ae021804706960124013802b179a181408d8945058a2a8a015c33d09120db2013c0271059006600780490086006401d804115c22ab42508447021a305c298820100562a5200ec049095a010c3f887bd0fa6128422383ab182e05241008b79003901061bb80168077006400784890086005c1e7801b12f625cc250844706b604343cb8e9300fe12bc03840198082005a007c08f003228e4023803b001e284201dc4750696010c625803b099212241e7807b0122092c4f982370e7d006600b804d003201061a98a1e8033122400b805100320104029897b06b61e5a029c0410086005c5bd862300a6056c3e4835b1529014e3cf835b13990066021801712e62ab45bd835b0c46271404487d300322a32028c4890086014c4f9404d802e0ddc56f404b89421224021807b0eaa376c08d81f9049601dc02a820116ee27ba021c00b106900f609b804b015100d61e184a1006900e61e484a100b60b7400385c718d500de0d685190c8d00d61ba8656805f2cd465e402981760eac38f402784c6187a012c0491579006e024898c8017006c3d68d930015006e03c801b0017002c4b0401f962a32cc56f401b9b26005c0468a110036007c532801f0036011c2b789f700430de400b401f975a167c30e8049002e287c023856f02d620b41bc8b108037023c5d6859f16762d4c50f400b802e002c017801386be28da005c00b072e006c010801f00260dec58d401b804a002c01b801b0092009c5388a79020e00a200dc0130016009c00d837b006a00e41a98a03007a010c30b8ad880871aa430b8ade807b2c2458d8ae10a62347c10a8072807300940098027157a2aec0978ab4806b0dec00d80250026002c01a803915762ad420e8d1f04fe27142cf81c31676155201cc025157900d61bd801b06a628ec01a800a8037002c0718105003500de244800b006e038c6fb81050072006e5018325003500e66828e2b14aa01240a18043049a29ec6c28284806f00dc1bd800b004e01a42d08379009a2c440898bb9128900de005802f06a600d630b8a1e805f0094508402980d2167c30e8e4114b20d4c53240258026002c024896b00521094012803513fa00bc6458a76805f038c01740358106002a012c96b009200d401b835914f22c6c0128ae0806f012458b4035805225ac01b8237006a25ac1ac8a7714ca2ff424e86d0805325ac62c8049161200dc11b8a708027004c1bd8a3a8027002c009835306be00a4005803f146e00f450f81710072086c4d0403d8b5e16643108b571c8232444e64037804e1a6435285ad0b42184c04d85b6802701ec0098489006e02fc50840378016284462c89f3046e28cc15c80751c0100a651b802113e5004e00580511b79002e0058017067e1eb2007c0ab1059002e3d6808f0016004c1b2800f002600d40148a77006e0d6c532403780b23192014c01300520d6c2fe8ade806b2c540328a748053111c1ff400f93e6003c11b8015867a0ed4024807b0496019c519400f80260cf4007842506ca01d41bc80371bee00545328adb1a9624da00acdf7008e005453a8a73124a20b42e18c6e802b147c5a9400b811e01f401a81c303e6079c005808100ba0054014808b031e002c01a81f300ba079c00a844d18fe00f2005c03503ce07cc1ad80630e42002c4b583790092021c5be806b040210a41988a2503021482043cad912a22762035c04916fa3134100861105fe18746ea833d076a2b8c56c8adb07560b9a01ac01700920d944b58721006a002c0358d75140501ae08280870a663892005c33d009225ac01a83790e42063c0058a031bee021c299806a805311341078028811f))) (q (ReplayFast.packedGroup 4 0x1ec0008004800f000c005807b13b2002402489e08007012451d800f02aa010c1e78003019e00340038bcd0aa60492003c003001e00e400383cf0086000c067800f02aa0034180805701461fba003c3cf0086000c067800f02aa0034264800700f604f42778c810442130426182e304da09c43fb81b9093607ea006c9f3001e000c1e4812d197a16b42e08b888007000c4f9800d000e003c0aa8043079e32d462580c7076a0054008879f0026271200ac3cf076a003c0aa80c70f1e24bc009c0bb07561aea008c00d00860f3c62583b5196a088400381271406004400986350fa5004e00780bb001e001c0218221024e00440aa8cb5018e0af2008cdc704f20a8c138400d8006001c007815500860f3c006801113be29dc0938a0304ee004c39480c70d7201841da806e8027001c4ef801706b60d841b28adf1576254458a401193e612840078043024e280c0108037146900360018007001e05540218017079e240c4928943060224bc1d5802307860de449f4003922a000c0038011001a2682008c00304a613240218019010a1eb2001c23704a613240038043079e01ec0088003122a092c3d680851406005413b8a11030a1ba2001c0110006003a008c9a1000f004c007815500860f3c00386e11799001e00883cf076a012400980431a0e) (q (ReplayFast.packedGroup 2 0x28cc00b808f008600041b2807b0006002c047800502aa031c021800f001a094c0048de5046e001c00084890092092c50880450f9202ec35b400d801a27ca007c35f0001003602180490006002c03d8d07001228ea003c00d000e0634001800b00f60024047400d800628ca003c00703be010a000c0030016) (ReplayFast.packedGroup 0 0x5c1be88a90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21074 : (runProg 6 (evenMask 217) (s21074,get4 s21074 0) p21074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h85 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u10 := (R (R (R (R (R Z7220 u21 21) u44 44) u74 74) u85 85) u108 108)
  have good : Claims4 f s21074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6887,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z7579 u21 21) u85 85),Z1095,Z1095⟩,Z2401,Z3593⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z7058,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7675,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R Z2641 u123 123),Z3824⟩,⟨⟨Z686,Z7311,Z686,Z686⟩,⟨(R u91 Z1590 91),Z7817,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z3074 u59 59),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),Z7463,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u103 (R u101 Z1996 101) 103),(R Z3314 u120 120),Z6742⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z6950,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1137,(R (R Z7599 u21 21) u85 85),Z1137,Z1137⟩,Z2465,Z3645⟩,⟨⟨(R u10 Z480 10),(R (R Z7095 u21 21) u85 85),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1404 27),(R (R Z7715 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 Z2703 37),Z3874⟩,⟨⟨Z717,(R (R Z7331 u21 21) u85 85),Z717,Z717⟩,⟨Z1640,Z7834,Z1640,Z1640⟩,(R u121 Z3144 121),(R (R Z5047 u56 56) u120 120)⟩,⟨⟨Z922,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z922,Z922⟩,Z2117,Z3373,Z6800⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6970 u21 21) u85 85),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,(R (R Z7619 u21 21) u85 85),Z1181,Z1181⟩,Z2541,Z3721⟩,⟨⟨Z582,Z7118,Z582,Z582⟩,⟨Z1501,Z7754,Z1501,Z1501⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z752,(R (R Z7379 u44 44) u108 108),Z752,Z752⟩,(R (R (R Z1734 u33 33) u36 36) u38 38),Z3199,(R (R Z5582 u56 56) u120 120)⟩,⟨⟨Z985,Z7520,Z985,Z985⟩,(R (R Z2217 u108 108) u123 123),Z3443,Z6825⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z7002 u44 44) u108 108),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1228,Z7649,Z1228,Z1228⟩,Z2583,Z3784⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7154 u44 44) u108 108),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1539,(R (R Z7780 u44 44) u108 108),Z1539,Z1539⟩,(R u121 Z2942 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z790,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z790,Z790⟩,(R u100 Z1857 100),Z3264,Z6717⟩,⟨⟨Z1018,(R (R Z7550 u44 44) u108 108),Z1018,Z1018⟩,(R Z2353 u38 38),Z3496,Z6851⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6894 u44 44) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1109,(R (R Z7585 u21 21) u85 85),Z1109,Z1109⟩,Z2437,Z3614⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z7071,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1380 91),Z7683,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2647,Z3835⟩,⟨⟨(R u10 Z690 10),Z7317,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1597 91),(R (R Z7821 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z3100 u123 123),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u65 Z859 65),(R (R Z7470 u44 44) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u103 (R u101 Z2000 101) 103),Z3319,(R (R Z6766 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6957,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,(R (R Z7606 u21 21) u85 85),Z1141,Z1141⟩,Z2481,Z3665⟩,⟨⟨(R u10 Z484 10),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1424 91),Z7727,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u37 Z2714 37),Z3880⟩,⟨⟨(R Z723 u74 74),(R (R Z7346 u44 44) u108 108),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1648,Z7849,Z1648,Z1648⟩,Z3172,Z5199⟩,⟨⟨Z932,(R (R Z7498 u21 21) u85 85),Z932,Z932⟩,Z2134,Z3380,(R (R Z6808 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6978,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u85 85),(R (R Z7623 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2554,Z3743⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7130 u44 44) u108 108),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1511,Z7759,Z1511,Z1511⟩,Z2806,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z758,Z7389,Z758,Z758⟩,(R (R Z1763 u97 97) u102 102),Z3206,Z5674⟩,⟨⟨Z995,Z7526,Z995,Z995⟩,(R u37 Z2285 37),Z3452,(R (R Z6832 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z7016 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1249 u120 120),Z7658,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2587,Z3791⟩,⟨⟨Z674,Z7158,Z674,Z674⟩,⟨Z1552,(R (R Z7798 u44 44) u108 108),Z1552,Z1552⟩,(R u57 Z2949 57),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R (R Z7420 u21 21) u85 85),(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R u100 Z1866 100) u108 108),Z3270,Z6722⟩,⟨⟨Z1028,Z7555,Z1028,Z1028⟩,Z2371,Z3540,(R (R Z6863 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6921,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z1113,Z1113⟩,Z2444,Z3632⟩,⟨⟨(R u65 Z450 65),(R (R Z7082 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),Z7693,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2670 u36 36) u56 56),Z3854⟩,⟨⟨Z700,(R (R Z7322 u21 21) u85 85),Z700,Z700⟩,⟨Z1620,(R (R Z7825 u44 44) u108 108),Z1620,Z1620⟩,(R u57 Z3106 57),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z887,Z7478,Z887,Z887⟩,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z3327,Z6774⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6962 u21 21) u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z7611 u21 21) u85 85),Z1148,Z1148⟩,(R Z2486 u108 108),Z3690⟩,⟨⟨(R u27 Z531 27),(R (R Z7104 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),Z7743,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2762,Z3890⟩,⟨⟨Z729,Z7357,Z729,Z729⟩,Z1652,Z3178,Z5354⟩,⟨⟨(R u27 Z941 27),Z7503,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2148,Z3386,(R (R Z6813 u21 21) u85 85)⟩⟩,⟨⟨⟨Z141,Z6988,Z141,Z141⟩,⟨(R Z1200 u85 85),(R (R Z7632 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2560,Z3749⟩,⟨⟨Z621,Z7135,Z621,Z621⟩,⟨Z1520,Z7766,Z1520,Z1520⟩,(R (R Z2831 u39 39) u56 56),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z775,(R (R Z7398 u21 21) u85 85),Z775,Z775⟩,(R (R (R Z1788 u33 33) u36 36) u39 39),Z3219,(R (R Z5743 u56 56) u120 120)⟩,⟨⟨Z1002,Z7537,Z1002,Z1002⟩,Z2335,Z3470,Z6840⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z7020 u44 44) u108 108),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7667 u44 44) u108 108),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2594,Z3805⟩,⟨⟨(R u10 Z678 10),Z7167,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1565 27),(R (R Z7802 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2973 121),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z810,Z7438,Z810,Z810⟩,(R (R u100 Z1870 100) u108 108),Z3277,Z6729⟩,⟨⟨Z1032,(R (R Z7570 u21 21) u85 85),Z1032,Z1032⟩,(R (R Z2379 u102 102) u109 109),Z3550,(R (R Z6867 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6939 u44 44) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,(R (R Z7594 u21 21) u85 85),Z1133,Z1133⟩,Z2451,Z3639⟩,⟨⟨(R u10 Z471 10),(R (R Z7088 u44 44) u108 108),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1400 27),Z7701,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2688,Z3861⟩,⟨⟨Z707,(R (R Z7327 u21 21) u85 85),Z707,Z707⟩,⟨Z1626,(R (R Z7829 u44 44) u108 108),Z1626,Z1626⟩,(R u57 Z3118 57),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z906,(R (R Z7490 u21 21) u85 85),Z906,Z906⟩,(R u57 Z2067 57),Z3353,(R (R Z6793 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6966 u21 21) u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z1167,Z1167⟩,(R u57 Z2503 57),Z3696⟩,⟨⟨(R u10 Z567 10),(R (R Z7111 u44 44) u108 108),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1470 u25 25),(R (R Z7750 u44 44) u108 108),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R Z2778 u38 38),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z742,Z7372,Z742,Z742⟩,Z1656,Z3187,(R (R Z5499 u56 56) u120 120)⟩,⟨⟨(R u91 Z967 91),Z7510,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2167 u74 74) u108 108),Z3413,(R (R Z6817 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6995,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7645 u44 44) u108 108),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2579,Z3763⟩,⟨⟨Z647,Z7147,Z647,Z647⟩,⟨Z1530,(R (R Z7776 u44 44) u108 108),Z1530,Z1530⟩,(R u121 Z2931 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z780,Z7407,Z780,Z780⟩,(R u100 Z1850 100),(R Z3259 u123 123),(R (R Z5848 u56 56) u120 120)⟩,⟨⟨Z1006,(R (R Z7546 u44 44) u108 108),Z1006,Z1006⟩,Z2345,Z3486,Z6845⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7027,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7671 u44 44) u108 108),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R Z2616 u59 59),Z3816⟩,⟨⟨(R u10 Z682 10),(R (R Z7300 u44 44) u108 108),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1580 91),Z7808,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2978 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z7450,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u103 (R u101 Z1986 101) 103),Z3296,Z6736⟩,⟨⟨Z1038,(R (R Z7574 u21 21) u85 85),Z1038,Z1038⟩,Z2386,Z3577,Z6876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6888 u21 21) u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z1106,Z1106⟩,(R Z2403 u39 39),Z3596⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z7061 u44 44) u108 108),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1363 27),Z7676,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2642 u123 123),Z3825⟩,⟨⟨Z687,(R (R Z7313 u44 44) u108 108),Z687,Z687⟩,⟨(R u91 Z1591 91),(R (R Z7818 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z3075 u44 44) u59 59),(R (R Z4870 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z7467,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u103 (R u101 Z1997 101) 103),(R Z3315 u120 120),Z6743⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6952 u44 44) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R (R Z7602 u21 21) u85 85),Z1138,Z1138⟩,Z2475,Z3649⟩,⟨⟨(R u10 Z481 10),(R (R Z7096 u21 21) u85 85),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1421 91),(R (R Z7716 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u37 Z2706 37),Z3875⟩,⟨⟨(R Z718 u74 74),Z7333,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1642,Z7836,Z1642,Z1642⟩,Z3158,(R (R Z5111 u56 56) u120 120)⟩,⟨⟨Z924,(R (R Z7495 u21 21) u85 85),Z924,Z924⟩,Z2122,Z3375,Z6803⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6972,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1182,(R (R Z7620 u21 21) u85 85),Z1182,Z1182⟩,Z2547,Z3722⟩,⟨⟨Z596,(R (R Z7121 u44 44) u108 108),Z596,Z596⟩,⟨Z1506,Z7755,Z1506,Z1506⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z753,(R (R Z7380 u44 44) u108 108),Z753,Z753⟩,(R (R (R Z1735 u33 33) u36 36) u38 38),Z3200,(R (R Z5583 u56 56) u120 120)⟩,⟨⟨Z989,Z7523,Z989,Z989⟩,(R u37 Z2278 37),Z3445,Z6826⟩⟩,⟨⟨⟨(R u100 Z187 100),Z7007,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1229,Z7650,Z1229,Z1229⟩,Z2584,Z3786⟩,⟨⟨Z671,(R (R Z7155 u44 44) u108 108),Z671,Z671⟩,⟨Z1542,(R (R Z7781 u44 44) u108 108),Z1542,Z1542⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),(R (R Z7417 u21 21) u85 85),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u100 Z1860 100),Z3265,(R (R Z6718 u21 21) u85 85)⟩,⟨⟨Z1021,(R (R Z7551 u44 44) u108 108),Z1021,Z1021⟩,(R Z2354 u38 38),Z3508,Z6852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6896,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,(R (R Z7586 u21 21) u85 85),Z1110,Z1110⟩,Z2438,Z3615⟩,⟨⟨Z406,Z7072,Z406,Z406⟩,⟨(R u91 Z1381 91),Z7688,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2649,Z3837⟩,⟨⟨Z691,Z7318,Z691,Z691⟩,⟨Z1606,(R (R Z7822 u44 44) u108 108),Z1606,Z1606⟩,(R (R Z3101 u108 108) u123 123),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z7471 u44 44) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2011,Z3321,Z6767⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6959 u21 21) u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u85 85),(R (R Z7607 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R Z2482 u108 108),Z3666⟩,⟨⟨(R u10 Z485 10),(R (R Z7101 u21 21) u85 85),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1425 91),Z7728,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2722 u21 21),Z3881⟩,⟨⟨Z724,Z7347,Z724,Z724⟩,Z1649,Z3173,Z5261⟩,⟨⟨Z933,(R (R Z7499 u21 21) u85 85),Z933,Z933⟩,(R u10 Z2135 10),Z3382,(R (R Z6810 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6982,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u85 85),(R (R Z7627 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2556,Z3745⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z7132,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1513,Z7761,Z1513,Z1513⟩,Z2819,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z772,Z7391,Z772,Z772⟩,Z1765,Z3208,Z5677⟩,⟨⟨Z999,Z7529,Z999,Z999⟩,(R u37 Z2291 37),Z3463,Z6833⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z7017 u44 44) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7660 u44 44) u108 108),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2590,Z3792⟩,⟨⟨Z675,Z7159,Z675,Z675⟩,⟨(R u27 Z1554 27),(R (R Z7799 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2952 57),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z804,(R (R Z7422 u21 21) u85 85),Z804,Z804⟩,(R u100 Z1867 100),Z3271,(R (R Z6724 u44 44) u108 108)⟩,⟨⟨Z1029,Z7560,Z1029,Z1029⟩,Z2374,Z3542,(R (R Z6864 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6926,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z7591 u21 21) u85 85),Z1114,Z1114⟩,Z2445,Z3633⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z7083,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7695,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R Z2672 u36 36) u56 56),Z3858⟩,⟨⟨Z701,(R (R Z7324 u21 21) u85 85),Z701,Z701⟩,⟨Z1621,(R (R Z7826 u44 44) u108 108),Z1621,Z1621⟩,(R u57 Z3110 57),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z896,Z7482,Z896,Z896⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3341,Z6777⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6963 u21 21) u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z1154,Z1154⟩,(R u57 Z2490 57),Z3691⟩,⟨⟨(R u91 Z544 91),(R (R Z7105 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),Z7744,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2774 u38 38) u56 56),Z3891⟩,⟨⟨Z732,Z7359,Z732,Z732⟩,Z1653,Z3180,(R (R Z5404 u56 56) u120 120)⟩,⟨⟨(R u27 Z945 27),Z7504,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2160,Z3388,(R (R Z6814 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6992,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1201,Z7633,Z1201,Z1201⟩,Z2563,Z3750⟩,⟨⟨(R Z640 u5 5),(R (R Z7138 u44 44) u108 108),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1526,Z7768,Z1526,Z1526⟩,(R (R Z2854 u117 117) u120 120),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨Z776,Z7401,Z776,Z776⟩,(R u100 Z1845 100),(R Z3233 u59 59),(R (R Z5749 u56 56) u120 120)⟩,⟨⟨Z1003,(R (R Z7539 u44 44) u108 108),Z1003,Z1003⟩,Z2336,Z3472,(R (R Z6841 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z7021 u44 44) u108 108),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1307,(R (R Z7668 u44 44) u108 108),Z1307,Z1307⟩,Z2597,Z3810⟩,⟨⟨Z679,Z7168,Z679,Z679⟩,⟨(R u27 Z1566 27),Z7803,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2974 121),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z815,(R (R Z7446 u44 44) u108 108),Z815,Z815⟩,(R u37 Z1885 37),Z3280,Z6732⟩,⟨⟨Z1034,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1034,Z1034⟩,(R (R Z2380 u102 102) u109 109),Z3551,Z6869⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6946 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1134,(R (R Z7595 u21 21) u85 85),Z1134,Z1134⟩,Z2455,Z3641⟩,⟨⟨(R u10 Z472 10),Z7089,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1401 27),(R (R Z7705 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u100 Z2689 100),Z3866⟩,⟨⟨Z711,(R (R Z7328 u21 21) u85 85),Z711,Z711⟩,⟨Z1627,(R (R Z7830 u44 44) u108 108),Z1627,Z1627⟩,(R u57 Z3123 57),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z907,(R (R Z7491 u21 21) u85 85),Z907,Z907⟩,(R u57 Z2070 57),Z3357,Z6795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6967 u21 21) u85 85),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z1168,Z1168⟩,(R u121 Z2516 121),Z3716⟩,⟨⟨(R u10 Z576 10),Z7112,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1476,(R (R Z7751 u44 44) u108 108),Z1476,Z1476⟩,(R (R Z2779 u38 38) u56 56),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z744,Z7373,Z744,Z744⟩,Z1658,Z3192,(R (R Z5505 u56 56) u120 120)⟩,⟨⟨(R u91 Z971 91),Z7512,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2169 u74 74) u108 108),Z3415,Z6819⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6996,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7646,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2580,Z3775⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7151,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1535,(R (R Z7777 u44 44) u108 108),Z1535,Z1535⟩,(R u121 Z2932 121),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z781,Z7408,Z781,Z781⟩,(R u100 Z1851 100),(R Z3260 u123 123),(R (R Z5849 u56 56) u120 120)⟩,⟨⟨Z1008,(R (R Z7547 u44 44) u108 108),Z1008,Z1008⟩,Z2348,Z3489,Z6846⟩⟩,⟨⟨⟨Z300,Z7054,Z300,Z300⟩,⟨(R Z1355 u89 89),(R (R Z7672 u44 44) u108 108),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2618 u59 59),Z3817⟩,⟨⟨(R u10 Z683 10),(R (R Z7307 u21 21) u85 85),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1584 91),Z7810,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2979 121),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z825 u72 72),(R (R Z7454 u44 44) u108 108),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u103 (R u101 Z1987 101) 103),Z3297,Z6737⟩,⟨⟨Z1039,(R (R Z7575 u21 21) u85 85),Z1039,Z1039⟩,Z2389,Z3579,Z6877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6891,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,(R (R Z7582 u21 21) u85 85),Z1107,Z1107⟩,(R Z2406 u39 39),Z3603⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z7064,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7678,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2645 u123 123),Z3830⟩,⟨⟨(R u10 Z688 10),Z7314,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1592 91),(R (R Z7819 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3096,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z830,(R (R Z7468 u44 44) u108 108),Z830,Z830⟩,(R u103 (R u101 Z1998 101) 103),(R Z3316 u120 120),Z6745⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6953,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,(R (R Z7603 u21 21) u85 85),Z1139,Z1139⟩,Z2476,Z3661⟩,⟨⟨(R u10 Z482 10),(R (R Z7097 u21 21) u85 85),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1422 91),(R (R Z7717 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u37 Z2708 37),Z3876⟩,⟨⟨(R Z720 u74 74),(R (R Z7336 u44 44) u108 108),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1646,Z7837,Z1646,Z1646⟩,Z3166,(R (R Z5189 u56 56) u120 120)⟩,⟨⟨Z930,(R (R Z7496 u21 21) u85 85),Z930,Z930⟩,(R u10 Z2124 10),Z3376,(R (R Z6806 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6973,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1183,(R (R Z7621 u21 21) u85 85),Z1183,Z1183⟩,Z2551,Z3724⟩,⟨⟨Z608,Z7124,Z608,Z608⟩,⟨Z1507,Z7756,Z1507,Z1507⟩,(R (R Z2804 u102 102) u117 117),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z754,(R (R Z7381 u44 44) u108 108),Z754,Z754⟩,(R (R Z1737 u33 33) u38 38),Z3201,(R (R Z5643 u56 56) u120 120)⟩,⟨⟨Z990,(R (R Z7524 u44 44) u108 108),Z990,Z990⟩,(R u37 Z2281 37),Z3446,Z6827⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z7009 u44 44) u108 108),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1232,(R (R Z7653 u44 44) u108 108),Z1232,Z1232⟩,Z2585,Z3787⟩,⟨⟨(R u10 Z672 10),(R (R Z7156 u44 44) u108 108),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1545,Z7791,Z1545,Z1545⟩,Z2946,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R (R Z7418 u21 21) u85 85),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u100 Z1863 100),Z3267,Z6719⟩,⟨⟨Z1025,Z7552,Z1025,Z1025⟩,(R Z2355 u38 38),Z3509,Z6858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z6897,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1111,(R (R Z7588 u21 21) u85 85),Z1111,Z1111⟩,Z2439,Z3616⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z7075 u44 44) u108 108),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1387 91),(R (R Z7690 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2651,Z3839⟩,⟨⟨Z695,(R (R Z7320 u21 21) u85 85),Z695,Z695⟩,⟨Z1614,(R (R Z7823 u44 44) u108 108),Z1614,Z1614⟩,(R (R Z3102 u108 108) u123 123),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z7472 u44 44) u108 108),Z883,Z883⟩,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z3322,Z6769⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z6960 u21 21) u85 85),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1143 u85 85),(R (R Z7608 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2483 u108 108),Z3670⟩,⟨⟨(R u27 Z518 27),(R (R Z7102 u21 21) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),(R (R Z7734 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2753,Z3883⟩,⟨⟨Z726,Z7351,Z726,Z726⟩,Z1650,Z3174,Z5282⟩,⟨⟨Z935,(R (R Z7500 u21 21) u85 85),Z935,Z935⟩,(R u10 Z2136 10),Z3384,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6983,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u85 85),(R (R Z7628 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2557,Z3746⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z7133,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1514,Z7763,Z1514,Z1514⟩,(R (R Z2829 u39 39) u56 56),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z773,Z7392,Z773,Z773⟩,(R (R (R Z1786 u33 33) u36 36) u39 39),Z3210,(R (R Z5704 u56 56) u120 120)⟩,⟨⟨Z1000,(R (R Z7532 u44 44) u108 108),Z1000,Z1000⟩,(R u37 Z2294 37),Z3465,Z6835⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z7018 u44 44) u108 108),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7663,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2591,Z3795⟩,⟨⟨(R u10 Z676 10),Z7161,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1559 27),(R (R Z7800 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2953 57),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z806,(R (R Z7427 u44 44) u108 108),Z806,Z806⟩,(R (R u100 Z1868 100) u108 108),Z3274,Z6727⟩,⟨⟨Z1030,(R (R Z7567 u21 21) u85 85),Z1030,Z1030⟩,(R (R Z2376 u102 102) u109 109),Z3545,(R (R Z6865 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R (R Z7592 u21 21) u85 85),Z1115,Z1115⟩,Z2449,Z3635⟩,⟨⟨(R u10 Z460 10),Z7085,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1395 27),(R (R Z7698 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2673 u36 36) u56 56),Z3859⟩,⟨⟨Z705,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z705,Z705⟩,⟨Z1622,(R (R Z7827 u44 44) u108 108),Z1622,Z1622⟩,(R u57 Z3112 57),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z904,Z7483,Z904,Z904⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3351,(R (R Z6780 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1156,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z1156,Z1156⟩,(R u57 Z2497 57),Z3692⟩,⟨⟨Z560,(R (R Z7106 u21 21) u85 85),Z560,Z560⟩,⟨(R u91 Z1430 91),(R (R Z7748 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2776 u38 38) u56 56),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z733,Z7360,Z733,Z733⟩,Z1654,Z3181,(R (R Z5408 u56 56) u120 120)⟩,⟨⟨(R u27 Z951 27),(R (R Z7505 u44 44) u108 108),(R u27 Z951 27),(R u27 Z951 27)⟩,(R (R Z2165 u74 74) u108 108),Z3390,(R (R Z6815 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6993,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,(R (R Z7636 u44 44) u108 108),Z1206,Z1206⟩,Z2571,Z3756⟩,⟨⟨(R Z642 u5 5),Z7139,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,(R (R Z7769 u44 44) u108 108),Z1527,Z1527⟩,(R u57 Z2926 57),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z777,(R (R Z7404 u44 44) u108 108),Z777,Z777⟩,(R u100 Z1847 100),(R Z3234 u59 59),(R (R Z5813 u56 56) u120 120)⟩,⟨⟨Z1004,Z7541,Z1004,Z1004⟩,Z2341,Z3475,Z6842⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z7023,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u10 Z1321 10),(R (R Z7669 u44 44) u108 108),(R u10 Z1321 10),(R u10 Z1321 10)⟩,Z2600,Z3811⟩,⟨⟨Z680,(R (R Z7294 u21 21) u85 85),Z680,Z680⟩,⟨(R u27 Z1570 27),Z7804,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2975 121),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z819,Z7448,Z819,Z819⟩,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R Z3285 u56 56),Z6734⟩,⟨⟨Z1035,(R (R Z7572 u21 21) u85 85),Z1035,Z1035⟩,(R Z2381 u102 102),Z3572,Z6872⟩⟩⟩,⟨⟨⟨⟨Z35,Z6948,Z35,Z35⟩,⟨Z1135,(R (R Z7596 u21 21) u85 85),Z1135,Z1135⟩,(R Z2458 u44 44),Z3642⟩,⟨⟨(R u10 Z475 10),Z7091,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1402 27),(R (R Z7713 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u100 Z2693 100),Z3868⟩,⟨⟨Z712,(R (R Z7329 u21 21) u85 85),Z712,Z712⟩,⟨Z1629,(R (R Z7832 u44 44) u108 108),Z1629,Z1629⟩,(R u121 Z3132 121),Z4908⟩,⟨⟨Z909,(R (R Z7492 u21 21) u85 85),Z909,Z909⟩,(R u57 Z2076 57),Z3359,Z6796⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6968 u21 21) u85 85),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1170 u21 21),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u121 Z2529 121),Z3718⟩,⟨⟨(R u10 Z577 10),Z7113,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7752 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2797,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z747,(R (R Z7377 u44 44) u108 108),Z747,Z747⟩,Z1712,Z3196,(R (R Z5538 u56 56) u120 120)⟩,⟨⟨(R u91 Z973 91),(R (R Z7515 u44 44) u108 108),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2193 u44 44) u59 59),Z3417,(R (R Z6822 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6997,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1226 u8 8) u56 56),Z7647,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2581,Z3776⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7152 u44 44) u108 108),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1537,(R (R Z7778 u44 44) u108 108),Z1537,Z1537⟩,(R u121 Z2933 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z784,(R (R Z7412 u21 21) u85 85),Z784,Z784⟩,(R u100 Z1854 100),(R Z3262 u123 123),(R (R Z5871 u56 56) u120 120)⟩,⟨⟨Z1009,(R (R Z7548 u44 44) u108 108),Z1009,Z1009⟩,(R Z2350 u38 38),Z3491,(R (R Z6849 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z7055 u21 21) u85 85),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7673,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2623,Z3818⟩,⟨⟨(R u10 Z684 10),Z7309,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1585 91),Z7811,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2981 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z7461 u44 44) u108 108),Z826,Z826⟩,(R u103 (R u101 Z1988 101) 103),Z3303,Z6738⟩,⟨⟨Z1040,(R (R Z7576 u21 21) u85 85),Z1040,Z1040⟩,Z2392,Z3589,Z6878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6892,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,(R (R Z7584 u21 21) u85 85),Z1108,Z1108⟩,Z2435,Z3613⟩,⟨⟨(R u103 Z346 103),Z7068,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1379 91),Z7682,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2646 u123 123),Z3833⟩,⟨⟨(R u10 Z689 10),Z7315,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1596 91),(R (R Z7820 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z3099 u108 108) u123 123),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z7469 u44 44) u108 108),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,(R u103 (R u101 Z1999 101) 103),Z3317,Z6765⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z6954,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1140,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z1140,Z1140⟩,Z2477,Z3663⟩,⟨⟨(R u10 Z483 10),(R (R Z7099 u21 21) u85 85),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1423 91),Z7721,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u37 Z2712 37),Z3879⟩,⟨⟨(R Z722 u74 74),Z7343,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1647,Z7840,Z1647,Z1647⟩,Z3167,Z5191⟩,⟨⟨Z931,(R (R Z7497 u21 21) u85 85),Z931,Z931⟩,(R u10 Z2126 10),Z3378,(R (R Z6807 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6975 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u85 85),(R (R Z7622 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2553,Z3742⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z7126,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1510,Z7757,Z1510,Z1510⟩,(R (R Z2805 u102 102) u120 120),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z755,Z7386,Z755,Z755⟩,(R u100 Z1752 100),Z3204,(R (R Z5649 u56 56) u120 120)⟩,⟨⟨Z992,Z7525,Z992,Z992⟩,(R u37 Z2284 37),Z3449,Z6829⟩⟩,⟨⟨⟨Z247,Z7012,Z247,Z247⟩,⟨(R Z1248 u72 72),Z7654,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2586,Z3789⟩,⟨⟨Z673,(R (R Z7157 u44 44) u108 108),Z673,Z673⟩,⟨Z1550,(R (R Z7797 u44 44) u108 108),Z1550,Z1550⟩,(R u57 Z2947 57),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z801 u8 8),(R (R Z7419 u21 21) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,(R (R u100 Z1865 100) u108 108),Z3268,Z6721⟩,⟨⟨Z1027,Z7554,Z1027,Z1027⟩,Z2367,Z3539,Z6859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6900,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,(R (R Z7589 u21 21) u85 85),Z1112,Z1112⟩,Z2443,Z3620⟩,⟨⟨(R u65 Z443 65),Z7078,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z7691,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2662,Z3841⟩,⟨⟨Z699,(R (R Z7321 u21 21) u85 85),Z699,Z699⟩,⟨Z1615,(R (R Z7824 u44 44) u108 108),Z1615,Z1615⟩,(R (R Z3103 u108 108) u123 123),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z884,Z7474,Z884,Z884⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3326,(R (R Z6772 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z6961 u21 21) u85 85),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1145 u85 85),(R (R Z7609 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2485,Z3689⟩,⟨⟨(R u27 Z522 27),(R (R Z7103 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),Z7742,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2760,Z3886⟩,⟨⟨Z728,(R (R Z7355 u44 44) u108 108),Z728,Z728⟩,Z1651,Z3175,(R (R Z5303 u56 56) u120 120)⟩,⟨⟨(R u27 Z938 27),Z7502,(R u27 Z938 27),(R u27 Z938 27)⟩,(R u10 Z2137 10),Z3385,(R (R Z6812 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6986,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,(R (R Z7630 u21 21) u85 85),Z1199,Z1199⟩,Z2558,Z3747⟩,⟨⟨Z618,Z7134,Z618,Z618⟩,⟨Z1515,Z7764,Z1515,Z1515⟩,(R (R Z2830 u39 39) u56 56),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z774,Z7395,Z774,Z774⟩,(R (R (R Z1787 u33 33) u36 36) u39 39),Z3211,(R (R Z5734 u56 56) u120 120)⟩,⟨⟨Z1001,Z7535,Z1001,Z1001⟩,Z2329,Z3469,Z6837⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z7019 u44 44) u108 108),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7664,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2593,Z3799⟩,⟨⟨(R u10 Z677 10),Z7166,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1560 27),(R (R Z7801 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2954 57),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨Z809,(R (R Z7437 u44 44) u108 108),Z809,Z809⟩,(R (R u100 Z1869 100) u108 108),Z3276,Z6728⟩,⟨⟨Z1031,(R (R Z7568 u21 21) u85 85),Z1031,Z1031⟩,(R (R Z2377 u102 102) u109 109),Z3546,(R (R Z6866 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6933 u21 21) u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,(R (R Z7593 u21 21) u85 85),Z1132,Z1132⟩,Z2450,Z3637⟩,⟨⟨(R u10 Z463 10),Z7086,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u27 Z1399 27),Z7699,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u100 Z2687 100),Z3860⟩,⟨⟨Z706,(R (R Z7326 u21 21) u85 85),Z706,Z706⟩,⟨Z1623,(R (R Z7828 u44 44) u108 108),Z1623,Z1623⟩,(R u57 Z3117 57),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z905,(R (R Z7489 u21 21) u85 85),Z905,Z905⟩,(R u103 (R u100 Z2042 100) 103),Z3352,(R (R Z6786 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6965 u21 21) u85 85),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z1158,Z1158⟩,(R u57 Z2499 57),Z3694⟩,⟨⟨Z565,Z7108,Z565,Z565⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7749 u44 44) u108 108),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R (R Z2777 u38 38) u56 56),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z739,(R (R Z7363 u44 44) u108 108),Z739,Z739⟩,Z1655,Z3186,(R (R Z5490 u56 56) u120 120)⟩,⟨⟨(R u27 Z954 27),Z7506,(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2166 u74 74) u108 108),Z3412,(R (R Z6816 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6994 u44 44) u108 108),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),Z7644,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2578,Z3758⟩,⟨⟨(R Z643 u5 5),(R (R Z7145 u44 44) u108 108),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1528,Z7771,Z1528,Z1528⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z778,Z7405,Z778,Z778⟩,(R u100 Z1848 100),(R Z3258 u123 123),(R (R Z5847 u56 56) u120 120)⟩,⟨⟨Z1005,Z7542,Z1005,Z1005⟩,Z2342,Z3483,Z6843⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7024,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u10 Z1324 10),(R (R Z7670 u44 44) u108 108),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2604,Z3813⟩,⟨⟨Z681,Z7297,Z681,Z681⟩,⟨(R u27 Z1572 27),Z7807,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2976 121),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z822,Z7449,Z822,Z822⟩,(R u103 (R u101 Z1985 101) 103),(R Z3288 u56 56),(R (R Z6735 u21 21) u85 85)⟩,⟨⟨Z1036,(R (R Z7573 u21 21) u85 85),Z1036,Z1036⟩,Z2382,Z3575,Z6873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6949,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1136,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z1136,Z1136⟩,Z2464,Z3644⟩,⟨⟨(R u10 Z478 10),Z7092,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1403 27),(R (R Z7714 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2695 u120 120),Z3873⟩,⟨⟨Z713,(R (R Z7330 u21 21) u85 85),Z713,Z713⟩,⟨Z1635,Z7833,Z1635,Z1635⟩,(R u121 Z3138 121),Z4970⟩,⟨⟨Z914,(R (R Z7493 u21 21) u85 85),Z914,Z914⟩,(R u121 Z2100 121),Z3372,(R (R Z6799 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6969 u21 21) u85 85),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R (R Z7618 u21 21) u85 85),Z1180,Z1180⟩,(R (R Z2537 u97 97) u117 117),Z3719⟩,⟨⟨(R u10 Z579 10),Z7115,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7753 u44 44) u108 108),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z751,(R (R Z7378 u44 44) u108 108),Z751,Z751⟩,(R (R (R Z1733 u33 33) u36 36) u38 38),Z3198,(R (R Z5577 u56 56) u120 120)⟩,⟨⟨(R u91 Z977 91),Z7516,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z2194 u44 44) u59 59),Z3441,Z6823⟩⟩,⟨⟨⟨(R u100 Z176 100),Z6999,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7648,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2582,Z3780⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7153 u44 44) u108 108),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1538,(R (R Z7779 u44 44) u108 108),Z1538,Z1538⟩,(R u121 Z2940 121),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z787,(R (R Z7415 u21 21) u85 85),Z787,Z787⟩,(R u100 Z1856 100),(R Z3263 u123 123),Z6713⟩,⟨⟨Z1011,(R (R Z7549 u44 44) u108 108),Z1011,Z1011⟩,(R Z2351 u38 38),Z3495,Z6850⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z7056,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7674,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2626,Z3823⟩,⟨⟨Z685,Z7310,Z685,Z685⟩,⟨(R u91 Z1586 91),Z7814,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2982 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z7462,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u103 (R u101 Z1995 101) 103),(R Z3312 u120 120),(R (R Z6741 u44 44) u108 108)⟩,⟨⟨Z1041,(R (R Z7578 u21 21) u85 85),Z1041,Z1041⟩,Z2398,Z3591,Z6881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21074 ok21074)
