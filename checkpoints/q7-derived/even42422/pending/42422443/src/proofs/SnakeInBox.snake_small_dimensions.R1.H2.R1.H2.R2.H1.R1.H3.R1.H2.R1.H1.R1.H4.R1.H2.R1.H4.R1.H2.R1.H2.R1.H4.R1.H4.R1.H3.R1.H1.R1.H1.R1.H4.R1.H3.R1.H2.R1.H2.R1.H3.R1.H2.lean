import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s38526 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 10773132750418941878306) (lf 7379508363183486566428) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325179) (lf 120954869964892) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 8117414157129253093408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828892453732493) (lf 117660831580246) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685025453) (lf 9298276011418640646208) (lf 12685025453) (lf 12685025453)) (node (lf 1794243) (lf 8117414143935113560072) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 891816085681651772) (lf 2056403) (lf 2056403))) (node (node (lf 10805780617) (lf 1144021520219095098) (lf 10805780617) (lf 10805780617)) (node (lf 1482931) (lf 98418102239246) (lf 1482931) (lf 1482931)) (node (lf 15101141145) (lf 8117414146134136815628) (lf 15101141145) (lf 15101141145)) (lf 16980353213)) (node (node (lf 34636696870927) (lf 864783497096069160) (lf 34636696870927) (lf 34636696870927)) (node (lf 105016045559963) (lf 135800692932644) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 120952453726222) (lf 123710025195735) (lf 123710025195735)) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 3154436131) (lf 7379472335485979164702) (lf 3154436131) (lf 3154436131)) (node (lf 106115691323553) (lf 8117197971152999383048) (lf 106115691323553) (lf 106115691323553)) (node (lf 136354744303784) (lf 8781650066171335786528) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 188435) (lf 1135014318682636312) (lf 188435) (lf 188435)) (node (lf 12684992677) (lf 846751500763291656) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 8781650052977196253192) (lf 14966972615) (lf 14966972615)) (node (lf 16980549861) (lf 999907975236288582) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952629915) (lf 1135017070347386952) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 974905) (lf 1112477079225761818) (lf 974905) (lf 974905)) (node (lf 6376087579) (lf 8781650055176219508748) (lf 6376087579) (lf 6376087579)) (lf 70927023808577)) (node (node (lf 999903581619609750) (lf 1035926880006225972) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 68723839311925) (lf 1071953475719815216) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 8191075029336124031002) (lf 70925010329681) (lf 70925010329681)) (lf 3375401))) (node (node (node (lf 22541666164743) (lf 3441003) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920724719606218145828) (lf 9297969755648862617644) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 178127595274312) (lf 6493947543058389352456) (lf 178127595274312) (lf 178127595274312)) (node (lf 7449960495) (lf 8781541981979301953572) (lf 7449960495) (lf 7449960495))) (node (node (lf 5704687641) (lf 963877533244899358) (lf 5704687641) (lf 5704687641)) (node (lf 16040583343) (lf 74775381598216) (lf 16040583343) (lf 16040583343)) (node (lf 6241820755) (lf 6493947545257412608012) (lf 6241820755) (lf 6241820755)) (node (lf 1693423836756623476) (lf 999920072146010204) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 6241394717) (lf 1135032463510175844) (lf 6241394717) (lf 6241394717)) (node (lf 1564823) (lf 792721498770374688) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 891800691847462926) (lf 53332555767837) (lf 53332555767837)) (lf 3326211)) (node (node (lf 123708011454623) (lf 1144037460319125600) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399665325) (lf 1112511166368432188) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181475939) (lf 8117414153830718210074) (lf 7181475939) (lf 7181475939)) (lf 3359035))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524425) (lf 8265006135112823734324) (lf 12416524425) (lf 12416524425)) (node (lf 4899528713) (lf 6493992579054663139336) (lf 4899528713) (lf 4899528713)) (node (lf 7449747505) (lf 846773495559323696) (lf 7449747505) (lf 7449747505))) (node (node (lf 14429642899) (lf 1135014320024813612) (lf 14429642899) (lf 14429642899)) (node (lf 97318524493969) (lf 98415686582284) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430036119) (lf 720652914783420428) (lf 14430036119) (lf 14430036119)) (lf 1144052860663316666)) (node (node (lf 121508719763613) (lf 837755302262030364) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120639513) (lf 98417029152800) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 96762392346638) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3211535)) (node (node (lf 2617548835) (lf 7822284261949826400280) (lf 2617548835) (lf 2617548835)) (node (lf 9298010295745849426076) (lf 120958292295760) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876133) (lf 6936714450018637217824) (lf 1876133) (lf 1876133)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370633253) (lf 7379562406379015110684) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1581121) (lf 130850474541107) (lf 1581121) (lf 1581121)) (node (lf 16711999689) (lf 891800692518862880) (lf 16711999689) (lf 16711999689))) (node (node (lf 9961593105863866925062) (lf 136352529252472) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11611185293) (lf 9372063005305799114848) (lf 11611185293) (lf 11611185293)) (node (lf 1679501) (lf 891787498379329544) (lf 1679501) (lf 1679501)) (node (lf 2007157) (lf 891816088902877244) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 12013142030) (lf 1482805) (lf 1482805)) (node (lf 1008923978503880856) (lf 891789697402585100) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 115457138711704186634747966)) (node (node (lf 86441664369572614550798358) (lf 900814493138354220) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 1112492473865175088) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612319) (lf 999920069864292366) (lf 140202699612319) (lf 140202699612319)) (lf 3326235))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (node (lf 11745435815) (lf 7084360459103108497438) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 693629111150690312) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16980418733) (lf 792723699739787300) (lf 16980418733) (lf 16980418733))) (node (node (lf 10403111059) (lf 878300893853155356) (lf 10403111059) (lf 10403111059)) (node (lf 26941189316623) (lf 891787497708085256) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223433) (lf 720652908340822028) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 8781641079862801956934) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830107) (lf 1135023667417153620) (lf 2214830107) (lf 2214830107)) (node (lf 319511) (lf 846761396367941658) (lf 319511) (lf 319511)) (node (lf 14832853203) (lf 738675003700232206) (lf 14832853203) (lf 14832853203)) (lf 8658067577)) (node (node (lf 35736342749209) (lf 1008908580776837178) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810925) (lf 98418102894640) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 738675006653104154) (lf 53332555735073) (lf 53332555735073)) (lf 3440943))) (node (node (node (lf 1188989886728839174) (lf 3441009) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11342766245) (lf 7379562415175108132908) (lf 11342766245) (lf 11342766245)) (node (lf 12027736550504854519879) (lf 8117261021547782684680) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 61030076833839) (lf 1071946878650286116) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1243039680132513810) (lf 1144021518340046878) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 35737416622125) (lf 720652909616037900) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 8117261023746805940236) (lf 14832804051) (lf 14832804051)) (lf 2040053)) (node (node (lf 4093878285) (lf 1144040762276560998) (lf 4093878285) (lf 4093878285)) (node (lf 2023575) (lf 846775146974248992) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 1071944679626637326) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3211529)) (node (node (lf 123705863938193) (lf 6346382606463792283672) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021021) (lf 103362683920444) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 891797393983979546) (lf 15504023779) (lf 15504023779)) (lf 3195197))) (node (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102266259734690) (lf 9371846808334429126708) (lf 102266259734690) (lf 102266259734690)) (node (lf 1646791) (lf 8191093033839028895752) (lf 1646791) (lf 1646791)) (node (lf 958515) (lf 8781541988576371720240) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 878307492533633076) (lf 2214797335) (lf 2214797335)) (node (lf 106114751766673) (lf 1071933684510515212) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150809) (lf 8117306059743079727116) (lf 14430150809) (lf 14430150809)) (lf 70926889361469)) (node (node (lf 990895282853224602) (lf 1008892088102420508) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711622837) (lf 846766893926080548) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 96765613572110) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 1368227) (lf 7084261378811794538524) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 122057803939920) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 8191093047033168429088) (lf 61029808365639) (lf 61029808365639)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 8265096193911231774748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 630578715562180616) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711983273) (lf 891800695740088352) (lf 16711983273) (lf 16711983273))) (node (node (lf 97317584773261) (lf 878294296514854936) (lf 97317584773261) (lf 97317584773261)) (node (lf 1417357) (lf 103366106472508) (lf 1417357) (lf 1417357)) (node (lf 7449747535) (lf 891787501600555016) (lf 7449747535) (lf 7449747535)) (node (lf 8389566565) (lf 103362683600956) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957989897477251082) (lf 1135014321366990912) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93091568025198314593337380) (lf 120958292295694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867118911640) (lf 891789700623810572) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1148555360443678910)) (node (node (lf 122606352326807) (lf 1144008873016803372) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026805) (lf 96762392371248) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194654) (lf 122054381387790) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244321))) (node (node (node (lf 4765048839) (lf 3391845) (lf 4765048839) (lf 4765048839)) (node (lf 15503515783) (lf 9371810767442782191646) (lf 15503515783) (lf 15503515783)) (node (lf 869299194036617376) (lf 846751500762988552) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16913301676) (lf 7305757420083579682852) (lf 16913301676) (lf 16913301676))) (node (node (lf 1946361875) (lf 1008913529384468508) (lf 1946361875) (lf 1946361875)) (node (lf 61027123585039) (lf 98415418146824) (lf 61027123585039) (lf 61027123585039)) (node (lf 12470404365078758055954) (lf 891789696731037708) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1040503) (lf 1071965571556163654) (lf 1040503) (lf 1040503))) (node (node (lf 1946378253) (lf 1144031966183538774) (lf 1946378253) (lf 1946378253)) (node (lf 1564857) (lf 98416626106394) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 84667764260878) (lf 16846151899) (lf 16846151899)) (lf 8658034753)) (node (node (lf 53330676293657) (lf 1008911879311720512) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919687708) (lf 103359462211635) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 12987084341976450596896) (lf 6936768489915630878746) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3391797))) (node (node (node (lf 92918464454791) (lf 3473779) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121808009) (lf 9371810775139363586092) (lf 97318121808009) (lf 97318121808009)) (node (lf 12027736550504854511622) (lf 6493974564656153624584) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140203773255855) (lf 8781650068370359042084) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1677910023) (lf 1026927928699289640) (lf 1677910023) (lf 1677910023)) (node (lf 4362477615) (lf 738667312688955404) (lf 4362477615) (lf 4362477615)) (node (lf 52232641470535) (lf 6051252709085342334988) (lf 52232641470535) (lf 52232641470535)) (lf 8523833451)) (node (node (lf 88521223397517) (lf 702645114417414168) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 87966299349024) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 891802890870751246) (lf 139103322218709) (lf 139103322218709)) (lf 3326217)) (node (node (lf 123708011454617) (lf 8264843990133075312664) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472877) (lf 135802974240838) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 999883785980477466) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 1155085) (lf 107212853870620) (lf 1155085) (lf 1155085)) (node (lf 12483674274) (lf 8265006138411358617658) (lf 12483674274) (lf 12483674274)) (node (lf 745551) (lf 7305703361494888349704) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 1071953475720052784) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 1026927929504596020) (lf 3825475609) (lf 3825475609)) (node (lf 864788446912544912) (lf 98415686975500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711868569) (lf 6936768482219049484300) (lf 16711868569) (lf 16711868569)) (lf 114852675792889672658288700)) (node (node (lf 1302559) (lf 774706006990356510) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 98417297195044) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 999902477677985806) (lf 69825498701855) (lf 69825498701855)) (lf 3293461)) (node (node (lf 29139809902627) (lf 9371657643955939688476) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228243487) (lf 130849870561360) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012120989734) (lf 7305703374689027883040) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408201)))) (node (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 9371954881531346681884) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 6493884492663606050824) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136354878750888) (lf 87969520812064) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 96767761850508) (lf 900827138058944536) (lf 96767761850508) (lf 96767761850508)) (node (lf 103915728511117) (lf 720650710592782344) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302181903) (lf 74775381278728) (lf 5302181903) (lf 5302181903)) (node (lf 16980582645) (lf 8781650081564498575420) (lf 16980582645) (lf 16980582645))) (node (node (lf 102814874558611) (lf 1008916280780783688) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098981675520925874) (lf 12013535246) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255152219) (lf 76974404534284) (lf 8255152219) (lf 8255152219)) (lf 70927023841401)) (node (node (lf 855771900802187414) (lf 900818891184865332) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860085) (lf 990888681219186736) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 6936696432321592819738) (lf 1843297) (lf 1843297)) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3408231) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663433) (lf 7379508369780556333096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 999873890375286792) (lf 1859779) (lf 1859779)) (node (lf 138553767592108) (lf 846766898489557028) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 5704491027) (lf 1144021518205829148) (lf 5704491027) (lf 5704491027)) (node (lf 16040468655) (lf 1071931485487259656) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1071933684510212108) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 1071978764487606352) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 1135030264486920288) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564851) (lf 1071941381091909658) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 84670985486350) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195139)) (node (node (lf 10625756967207516209176) (lf 1144019868133081152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187765) (lf 990895278289027123) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321377) (lf 8781442897289941483546) (lf 15101321377) (lf 15101321377)) (lf 3424567))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 9371954890327439704108) (lf 11342749833) (lf 11342749833)) (node (lf 8486466154191170060422) (lf 8117288043145546956808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139654017433774) (lf 846773492338098224) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 10268893331) (lf 878300894926897196) (lf 10268893331) (lf 10268893331)) (node (lf 4362477609) (lf 1112485874379390988) (lf 4362477609) (lf 4362477609)) (node (lf 14967038163) (lf 720652911562194956) (lf 14967038163) (lf 14967038163)) (lf 16980598971)) (node (node (lf 121506572230797) (lf 756690508969213980) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 999887084515123232) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 1071946878649925646) (lf 139103053717661) (lf 139103053717661)) (lf 3260685)) (node (node (lf 8265006124671624773776) (lf 6641602569237720039448) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100905906333) (lf 108860241657907) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876195) (lf 8781650062872800903194) (lf 1876195) (lf 1876195)) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 107214464483380) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350157) (lf 8412724209487914467392) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679555) (lf 8781442887394336833544) (lf 1679555) (lf 1679555)) (node (lf 2007219) (lf 990888683635441712) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929289) (lf 878307492936286266) (lf 88520954929289) (lf 88520954929289)) (node (lf 434227) (lf 135800423710734) (lf 434227) (lf 434227)) (node (lf 16711852233) (lf 8191147079233580695564) (lf 16711852233) (lf 16711852233)) (lf 139105067049149)) (node (node (lf 52229017165847) (lf 900806796556959774) (lf 52229017165847) (lf 52229017165847)) (node (lf 11585104751533025091634) (lf 999889283538378788) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105784551419033653416149022) (lf 990900775847247886) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424537)) (node (node (lf 29140078370853) (lf 7379472334386467536924) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 8590909520) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 8781442900588476366880) (lf 16040911015) (lf 16040911015)) (lf 3260747))))) (node (node (node (node (node (lf 286727) (lf 3260753) (lf 286727) (lf 286727)) (node (lf 10773348923201055662114) (lf 8264952078723155656732) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12819226783) (lf 1071978764487606323) (lf 12819226783) (lf 12819226783)) (node (lf 16711999717) (lf 8191201133424225517600) (lf 16711999717) (lf 16711999717))) (node (node (lf 918828892453707908) (lf 123158389719136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686285) (lf 9372062987713613070400) (lf 11879686285) (lf 11879686285)) (node (lf 119860593524930) (lf 8191201120230085984264) (lf 119860593524930) (lf 119860593524930)) (node (lf 2056371) (lf 8117459208518689669180) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 900827140743299136) (lf 12416458905) (lf 12416458905)) (node (lf 1532083) (lf 103358119960590) (lf 1532083) (lf 1532083)) (node (lf 16711950489) (lf 8191201122429109239820) (lf 16711950489) (lf 16711950489)) (lf 1139548161054572732)) (node (node (lf 52228882915343) (lf 1035920282936459304) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 846773490995847216) (lf 12685107355) (lf 12685107355)) (node (lf 140202833862871) (lf 122052099571726) (lf 140202833862871) (lf 140202833862871)) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (node (lf 3154436103) (lf 7895981169550786134046) (lf 3154436103) (lf 3154436103)) (node (lf 106115557171377) (lf 8190984947447971807240) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449960547) (lf 999887086797176864) (lf 7449960547) (lf 7449960547))) (node (node (lf 221203) (lf 1144021517937393688) (lf 221203) (lf 221203)) (node (lf 11611185293) (lf 846775145363636232) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 999873892657643528) (lf 16040714439) (lf 16040714439)) (node (lf 16980549845) (lf 1071965570347958342) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403986) (lf 1144024269602144328) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417831) (lf 738675004706947098) (lf 417831) (lf 417831)) (node (lf 6107586587) (lf 999876091680899084) (lf 6107586587) (lf 6107586587)) (lf 8658083937)) (node (node (lf 1318945) (lf 1116991673299042356) (lf 1318945) (lf 1318945)) (node (lf 35738221912093) (lf 1071955129416925232) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332689952801) (lf 8781370839695903424538) (lf 53332689952801) (lf 53332689952801)) (lf 3408169))) (node (node (node (lf 40134926082057) (lf 3539307) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 9371756731943835041836) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 21744091220) (lf 6936669400828223897608) (lf 21744091220) (lf 21744091220)) (node (lf 8523735143) (lf 891802894763343908) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704687645) (lf 1008913529518686238) (lf 5704687645) (lf 5704687645)) (node (lf 1071961176731410598) (lf 135798813884424) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7852499029) (lf 6936669403027247153164) (lf 7852499029) (lf 7852499029)) (node (lf 13872528070710259515448) (lf 1071977666184069212) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537319477261) (lf 1144039662764933220) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023615) (lf 806241101060374560) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 87966299193358) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3514795)) (node (node (lf 88521223381137) (lf 1144039659342381156) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399665309) (lf 1071960072789655603) (lf 103916399665309) (lf 103916399665309)) (node (lf 6778806307) (lf 8191201130125690634266) (lf 6778806307) (lf 6778806307)) (lf 3391803))) (node (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 9298023803242437673012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453641) (lf 7305649318299359805448) (lf 44535120453641) (lf 44535120453641)) (node (lf 8657707057) (lf 891809488611885104) (lf 8657707057) (lf 8657707057))) (node (node (lf 14429708439) (lf 900827139535339566) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783057) (lf 76973800554508) (lf 106114751783057) (lf 106114751783057)) (node (lf 9076798001593970114710) (lf 6493992581253686394892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 121508719730829) (lf 864776900026302492) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526453) (lf 792723697793630244) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 990888681219162126) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3244303)) (node (node (lf 11208532131) (lf 9371810764144247308312) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 120954265763920) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 7305649331493499338784) (lf 16443547813) (lf 16443547813)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 7822284264148849655836) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862583869) (lf 130853897240686) (lf 70922862583869) (lf 70922862583869)) (node (lf 16711999657) (lf 8117459193125526880288) (lf 16711999657) (lf 16711999657))) (node (node (lf 9961593105864873598986) (lf 138551552508028) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1417381) (lf 9372081032898448162936) (lf 1417381) (lf 1417381)) (node (lf 1695823) (lf 8117459179931387346952) (lf 1695823) (lf 1695823)) (node (lf 8121131109) (lf 990895278289190972) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437673631771) (lf 1026927930309902400) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286629) (lf 7986610190) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117015867253227672) (lf 8117459182130410602508) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204578824415)) (node (node (lf 88521357615255) (lf 1008900884195442732) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 891809487940640816) (lf 16845856923) (lf 16845856923)) (node (lf 140202699579551) (lf 1071977664975962126) (lf 140202699579551) (lf 140202699579551)) (lf 3440927))) (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (node (lf 15503532199) (lf 9371756724247253647390) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 720650709317566472) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369609389) (lf 8117360116132747804708) (lf 15369609389) (lf 15369609389))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 14161207443) (lf 14161207443)) (node (lf 34637904994319) (lf 891811141637423112) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513262256791076936) (lf 738667307118739468) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443416757) (lf 990900778263347270) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236557) (lf 1144030866671910996) (lf 18143888236557) (lf 18143888236557)) (node (lf 974887) (lf 1112492472388780058) (lf 974887) (lf 974887)) (node (lf 16846135515) (lf 792718200033984526) (lf 16846135515) (lf 16846135515)) (lf 8658067553)) (node (node (lf 53328528793625) (lf 1035930178541109306) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570745373) (lf 96765614153776) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313249) (lf 8191093043734633545754) (lf 70925010313249) (lf 70925010313249)) (lf 3522863))) (node (node (node (lf 9740205152083657170950) (lf 3482023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318121824393) (lf 7822284272944942678060) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664488512367419398) (lf 8191047997842755108872) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 69826438324271) (lf 90168544067620) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1243039680132513816) (lf 878296496611885096) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 3288719405) (lf 720652914179440652) (lf 3288719405) (lf 3288719405)) (node (lf 16443482325) (lf 8191048000041778364428) (lf 16443482325) (lf 16443482325)) (lf 2039993)) (node (node (lf 6241361933) (lf 1135043458626453624) (lf 6241361933) (lf 6241361933)) (node (lf 9076653869361316282518) (lf 891800691847618592) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 87969520418830) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3227913)) (node (node (lf 123708011454621) (lf 6641530511643681980440) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138605) (lf 135802303545404) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789603) (lf 8191246166121964421146) (lf 15369789603) (lf 15369789603)) (lf 3277117))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 11678351522) (lf 9371954894725486215220) (lf 11678351522) (lf 11678351522)) (node (lf 13490512009) (lf 8781388844198808289288) (lf 13490512009) (lf 13490512009)) (node (lf 1007667) (lf 891809491833110576) (lf 1007667) (lf 1007667))) (node (node (lf 1677910025) (lf 900827139937992756) (lf 1677910025) (lf 1677910025)) (node (lf 106114751733905) (lf 1071933685114978316) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101255881) (lf 8191093036038052151308) (lf 15101255881) (lf 15101255881)) (lf 68727329235005)) (node (node (lf 8117414157133615939724) (lf 1026906486611935260) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526441) (lf 891802890870874148) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034719) (lf 891816085010481166) (lf 53332690034719) (lf 53332690034719)) (lf 3195157)) (node (node (lf 1859747) (lf 7379409283991684235292) (lf 1859747) (lf 1859747)) (node (lf 8523358271) (lf 135804584968272) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012121219142) (lf 8781388857392947822624) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 8265105201110486532124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 5682227753418909384712) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369576617) (lf 990879885126402080) (lf 15369576617) (lf 15369576617))) (node (node (lf 97317584773257) (lf 878296495538143256) (lf 97317584773257) (lf 97317584773257)) (node (lf 103915728511141) (lf 16576544819) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465167) (lf 990866690986868744) (lf 5436465167) (lf 5436465167)) (node (lf 8389566517) (lf 8191345264005464424508) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957988797898440714) (lf 1144021520621748288) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134702859460773) (lf 135804450734094) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 990868890010124300) (lf 1794139) (lf 1794139)) (lf 1148555360443547838)) (node (node (lf 122608365609119) (lf 954858788178526254) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311931) (lf 98418102501424) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161129118) (lf 130850474541070) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277089))) (node (node (node (lf 10134560903) (lf 3424613) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 9371954882630858309662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 869298094524989600) (lf 891787497707782152) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15302492332) (lf 846766895268331556) (lf 15302492332) (lf 15302492332))) (node (node (lf 3556974611) (lf 1026927927893983260) (lf 3556974611) (lf 3556974611)) (node (lf 11142328850567662002214) (lf 135798813491208) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698586323) (lf 76971182768140) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 999920069864292432) (lf 974951) (lf 974951))) (node (node (lf 4093878299) (lf 1026943873429831776) (lf 4093878299) (lf 4093878299)) (node (lf 1515687) (lf 84670381948954) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 990876586591076366) (lf 14967070875) (lf 14967070875)) (lf 70926620958785)) (node (node (lf 10625612834976808796184) (lf 1026926277821235264) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899919622172) (lf 103366106153020) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12987084341976316379168) (lf 7305703371390492999706) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3473717))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879653541) (lf 8265042159511796252716) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093634) (lf 6936696422425988169736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139654017630414) (lf 999889285820432420) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 5838675991) (lf 1116999921246863400) (lf 5838675991) (lf 5838675991)) (node (lf 35737416605737) (lf 1112479277309526028) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 6493974566855176880140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8255266875)) (node (node (lf 103914654638235) (lf 810731505474502680) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 98417028759584) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 90165322481678) (lf 123709890928797) (lf 123709890928797)) (lf 3178765)) (node (node (lf 123708011454609) (lf 6346391613663047041048) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472861) (lf 990900775847247923) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806309) (lf 1071941381092147226) (lf 6778806309) (lf 6778806309)) (lf 3375425))) (node (node (node (lf 147336437276682) (lf 107212988088350) (lf 147336437276682) (lf 147336437276682)) (node (lf 1417261) (lf 8265042170506912530496) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 792708306576998408) (lf 647179) (lf 647179)) (node (lf 2023669) (lf 96765613834288) (lf 2023669) (lf 2023669))) (node (node (lf 3825410057) (lf 1116999922052169780) (lf 3825410057) (lf 3825410057)) (node (lf 864788446912512144) (lf 76974404853772) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101239497) (lf 7305703363693911605260) (lf 15101239497) (lf 15101239497)) (lf 14020088513050675216444)) (node (node (lf 18144022454287) (lf 810734804009386014) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 90167940087844) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938719) (lf 1071960072789655566) (lf 52232909938719) (lf 52232909938719)) (lf 3326229)) (node (node (lf 55528088969251) (lf 6346436651858344083484) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341871) (lf 135805658841168) (lf 8523341871) (lf 8523341871)) (node (lf 16040911075) (lf 792721500716531744) (lf 16040911075) (lf 16040911075)) (lf 3539273)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 9372062967922403770396) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228421268288241696) (lf 6936606350433440595976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 126459139653800) (lf 8191345248612301635616) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 96767761850504) (lf 954870333587488792) (lf 96767761850504) (lf 96767761850504)) (node (lf 12685025453) (lf 738665109102297096) (lf 12685025453) (lf 12685025453)) (node (lf 7449862223) (lf 8191345235418162102280) (lf 7449862223) (lf 7449862223)) (node (lf 16712114405) (lf 999902479959965756) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073885339) (lf 1026930679290298440) (lf 120409073885339) (lf 120409073885339)) (node (lf 1098979476296319140) (lf 16576937998) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 8191345237617185357836) (lf 6241869851) (lf 6241869851)) (lf 8658083965)) (node (node (lf 999887088878043286) (lf 954862086713409588) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723570860077) (lf 990890336124108848) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051153) (lf 7305631313796454940698) (lf 53332690051153) (lf 53332690051153)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3424615) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 6641611587432091074604) (lf 31339370061861) (lf 31339370061861)) (node (lf 6778691657) (lf 1071931485486956552) (lf 6778691657) (lf 6778691657)) (node (lf 1957999) (lf 891802891542118436) (lf 1957999) (lf 1957999))) (node (node (lf 5704687635) (lf 878307491057238046) (lf 5704687635) (lf 5704687635)) (node (lf 131403519221927) (lf 1112519958971924488) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 76974403993612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 122054381387856) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569883) (lf 1144037459110920203) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466535) (lf 84670985691162) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 738678302235164686) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 88521357631633) (lf 1008916277358231624) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557187757) (lf 999902477677985843) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101304993) (lf 792718205402873882) (lf 15101304993) (lf 15101304993)) (lf 3473719))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222793) (lf 9371954891426951331886) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489704943750) (lf 8191075019440519381000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144045712428351662) (lf 8117414165925346115632) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10671562903) (lf 878307491996762156) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 891811141905858572) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134471) (lf 8117288045344570212364) (lf 14430134471) (lf 14430134471)) (lf 17114816731)) (node (node (lf 121508719730843) (lf 774704907478728732) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120705081) (lf 1071944679626792992) (lf 8120705081) (lf 8120705081)) (node (lf 139103053652125) (lf 90168543707150) (lf 139103053652125) (lf 139103053652125)) (lf 3293453)) (node (node (lf 8265006124671624741008) (lf 7084360455804573614104) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7084401006900703232156) (lf 108863664685126) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789605) (lf 999883788262293530) (lf 15369789605) (lf 15369789605)) (lf 3178821))) (node (node (node (lf 774704907479523460) (lf 107215269789760) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538124849165) (lf 9150593972437638709312) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794253) (lf 792708309798223880) (lf 1794253) (lf 1794253)) (node (lf 2056439) (lf 8781650074967428808752) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 900827140340645946) (lf 10805780631) (lf 10805780631)) (node (lf 483379) (lf 90163376324622) (lf 483379) (lf 483379)) (node (lf 14295834777) (lf 8781442889593360089100) (lf 14295834777) (lf 14295834777)) (lf 16980549853)) (node (node (lf 34636831121423) (lf 1008893187614048286) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 1071946878650048548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 999907975236206606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473689)) (node (node (lf 55528357437477) (lf 8264916049926136627228) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 16576938064) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 792721503937757216) (lf 15503777959) (lf 15503777959)) (lf 3342667))))) (node (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 10773348927599102173218) (lf 8486313007608072929308) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17114325167) (lf 122054381387827) (lf 17114325167) (lf 17114325167)) (node (lf 15504023753) (lf 8781496943784004911136) (lf 15504023753) (lf 15504023753))) (node (node (lf 9961448981879698046982) (lf 125357412974692) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450157) (lf 9372081002112122585152) (lf 1450157) (lf 1450157)) (node (lf 1810637) (lf 8781496930589865377800) (lf 1810637) (lf 1810637)) (node (lf 1728691) (lf 8191246184813662093372) (lf 1728691) (lf 1728691))) (node (node (lf 12416393353) (lf 954870336271843392) (lf 12416393353) (lf 12416393353)) (node (lf 1466531) (lf 103366105989134) (lf 1466531) (lf 1466531)) (node (lf 16711753881) (lf 8781496932788888633356) (lf 16711753881) (lf 16711753881)) (lf 2089087)) (node (node (lf 52228882882575) (lf 810742500590780460) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845873339) (lf 846775148047990832) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862815) (lf 130849266335758) (lf 140202833862815) (lf 140202833862815)) (lf 3244315))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 8264916051025648255006) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 8781280757807751200776) (lf 106115557105825) (lf 106115557105825)) (node (lf 8255299691) (lf 1071944680835235872) (lf 8255299691) (lf 8255299691))) (node (node (lf 679955) (lf 878288799225069596) (lf 679955) (lf 679955)) (node (lf 12684992653) (lf 846751504722788360) (lf 12684992653) (lf 12684992653)) (node (lf 16040845519) (lf 1071931486695702536) (lf 16040845519) (lf 16040845519)) (node (lf 16980549813) (lf 108860241739846) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621714) (lf 1008922877850550356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417815) (lf 792718200235491354) (lf 417815) (lf 417815)) (node (lf 8255135771) (lf 1071933685718958092) (lf 8255135771) (lf 8255135771)) (lf 8658083905)) (node (node (lf 18144022470681) (lf 1144013271063314484) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311917) (lf 1112519961656279088) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329633) (lf 720660611364814874) (lf 70925010329633) (lf 70925010329633)) (lf 3457321))) (node (node (node (lf 1188972293469052934) (lf 3285391) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 10920724719606218145800) (lf 7084387488397454164012) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 7305604282303086018568) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 990882084149657636) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243022086335823890) (lf 1116999920575774750) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1450033) (lf 98415686041612) (lf 1450033) (lf 1450033)) (node (lf 761941) (lf 7305604284502109274124) (lf 761941) (lf 761941)) (node (lf 1693419988264583224) (lf 1071978765695696990) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 51129505521677) (lf 1117019164512288870) (lf 51129505521677) (lf 51129505521677)) (node (lf 1368215) (lf 792721503333777440) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 990879885126008846) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3383707)) (node (node (lf 106113677893785) (lf 1135043455203901560) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021045) (lf 103362683437107) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181492323) (lf 8781496940485470027802) (lf 7181492323) (lf 7181492323)) (lf 3440955))) (node (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550791341) (lf 9371810779537410097204) (lf 12550791341) (lf 12550791341)) (node (lf 5436416009) (lf 738665111048454152) (lf 5436416009) (lf 5436416009)) (node (lf 202318730346576) (lf 8117459201921619902512) (lf 202318730346576) (lf 202318730346576))) (node (node (lf 7895918115861830975622) (lf 1116999921649516590) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 135799081926668) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 7305649320498383061004) (lf 15101255893) (lf 15101255893)) (lf 70926889607261)) (node (node (lf 846764701413228684) (lf 900805697045331996) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622761) (lf 806241101328810020) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 999895880608120846) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3260687)) (node (node (lf 1351843) (lf 6346391615862070296604) (lf 1351843) (lf 1351843)) (node (lf 4362592315) (lf 135804450734160) (lf 4362592315) (lf 4362592315)) (node (lf 16443547813) (lf 738678305187987488) (lf 16443547813) (lf 16443547813)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 8265006121918684200988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010417) (lf 130850474614894) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503794345) (lf 8191246169420499304480) (lf 15503794345) (lf 15503794345))) (node (node (lf 88520417976457) (lf 139651064135806) (lf 88520417976457) (lf 88520417976457)) (node (lf 12684992653) (lf 135800021213210) (lf 12684992653) (lf 12684992653)) (node (lf 5436465223) (lf 8191246156226359771144) (lf 5436465223) (lf 5436465223)) (node (lf 8121131093) (lf 999902477678149692) (lf 8121131093) (lf 8121131093))) (node (node (lf 85231410240267290920763402) (lf 1035935129564659776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639461) (lf 16576544782) (lf 3825639461) (lf 3825639461)) (node (lf 1117010369560772760) (lf 8191246158425383026700) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 140203773386943)) (node (node (lf 105014166282395) (lf 1035922481959714860) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 891811144321777712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194702) (lf 120954869743630) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178785))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 15503515811) (lf 7379562407478526738462) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118368) (lf 738665108095483912) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980222125) (lf 8191147092427720228900) (lf 16980222125) (lf 16980222125))) (node (node (lf 14161240211) (lf 900827138327379996) (lf 14161240211) (lf 14161240211)) (node (lf 61026184060943) (lf 1112497968739041288) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 792710503452491788) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8781650087062056714310) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477275) (lf 1008923977362178134) (lf 33537319477275) (lf 33537319477275)) (node (lf 93696104730989123072213014) (lf 1112497969947000858) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 846761396367736846) (lf 14832853147) (lf 14832853147)) (lf 8658067521)) (node (node (lf 53330676293663) (lf 1135009370343440442) (lf 53330676293663) (lf 53330676293663)) (node (lf 95507501207548606221221916) (lf 135801498239024) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010214945) (lf 8781388854094412939290) (lf 70925010214945) (lf 70925010214945)) (lf 3178801))) (node (node (node (lf 1188989886728962057) (lf 3391859) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879653543) (lf 8265006130714777223212) (lf 11879653543) (lf 11879653543)) (node (lf 12027736546106405347334) (lf 8781343808202534502408) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438291503) (lf 8781641061171104284708) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910035) (lf 878300894658461736) (lf 1677910035) (lf 1677910035)) (node (lf 35737416622121) (lf 738667308125552652) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 8781343810401557757964) (lf 134155184283858) (lf 134155184283858)) (lf 8389615723)) (node (node (lf 6241624093) (lf 1144050657881211000) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 891800695136108576) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 792723697592205326) (lf 139103322218715) (lf 139103322218715)) (lf 3260681)) (node (node (lf 106113677861009) (lf 7084252369413516525592) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472885) (lf 108863664291910) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 891797397205205018) (lf 15504007331) (lf 15504007331)) (lf 3309885))) (node (node (node (lf 122891) (lf 3539327) (lf 122891) (lf 122891)) (node (lf 12483674284) (lf 9372062981116543303732) (lf 12483674284) (lf 12483674284)) (node (lf 13490512009) (lf 738665114269679624) (lf 13490512009) (lf 13490512009)) (node (lf 811091) (lf 990888681219424304) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 954870335466537012) (lf 18143619768329) (lf 18143619768329)) (node (lf 864788446912544936) (lf 1112519959240359948) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950551) (lf 8781388846397831544844) (lf 16711950551) (lf 16711950551)) (lf 14020102025499227619420)) (node (node (lf 990895282651873420) (lf 1116978479159509020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 891811143516471332) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 103359462211598) (lf 69825498701911) (lf 69825498701911)) (lf 3227925)) (node (node (lf 1351717) (lf 7895918118056491204636) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 130849266335795) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012121219110) (lf 738678308409212960) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 9371909845535072895004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 5903588682303826657288) (lf 70922862567457) (lf 70922862567457)) (node (lf 16711753897) (lf 999887084515360800) (lf 16711753897) (lf 16711753897))) (node (node (lf 87970662154376) (lf 878300893584719896) (lf 87970662154376) (lf 87970662154376)) (node (lf 97318390243469) (lf 74774776758280) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 999873890375827464) (lf 6375989319) (lf 6375989319)) (node (lf 7852564565) (lf 8781641074365243818044) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590957989897410068490) (lf 954873085252239432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846777897163571364) (lf 135805658841102) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376104027) (lf 999876089399083020) (lf 6376104027) (lf 6376104027)) (lf 1148553160883421374)) (node (node (lf 122606218076311) (lf 837768496401563700) (lf 122606218076311) (lf 122606218076311)) (node (lf 33539064504365) (lf 96765009854512) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918370892693662) (lf 6051252716781923729434) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326241))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 6641602578033813061672) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 74772159512584) (lf 1630403) (lf 1630403)) (node (lf 16913105068) (lf 8191201135623248773156) (lf 16913105068) (lf 16913105068))) (node (node (lf 5704458259) (lf 1116999920441557020) (lf 5704458259) (lf 5704458259)) (node (lf 11879702695) (lf 990866690986631176) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 990868890009583628) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 1071977664975962192) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 1035951072684589152) (lf 6241361947) (lf 6241361947)) (node (lf 1515671) (lf 135800021450778) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 999883785980035086) (lf 14698569883) (lf 14698569883)) (lf 8657838145)) (node (node (lf 10625756950164884652056) (lf 1116998270368809024) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714816837451367415836) (lf 103362079621180) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101321437) (lf 792718202181648410) (lf 15101321437) (lf 15101321437)) (lf 3359031))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 9371846803936382615596) (lf 101716168319113) (lf 101716168319113)) (node (lf 7896134315035445444742) (lf 7305631303900850290696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139654017630382) (lf 1071946879858491428) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2080563219) (lf 1135014319756378152) (lf 2080563219) (lf 2080563219)) (node (lf 3288703017) (lf 792710503654096908) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419007622332438) (lf 6936696424625011425292) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114833147)) (node (node (lf 121506840682651) (lf 900803498022076440) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 135800424103968) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218701) (lf 990882084149297166) (lf 139103322218701) (lf 139103322218701)) (lf 3195149)) (node (node (lf 8264866511433774596240) (lf 6641539518842936737816) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103915996946589) (lf 999907975236206643) (lf 103915996946589) (lf 103915996946589)) (node (lf 7852564517) (lf 84670985928730) (lf 7852564517) (lf 7852564517)) (lf 3440961))) (node (node (node (lf 147337511018506) (lf 107213659177000) (lf 147337511018506) (lf 147337511018506)) (node (lf 33538393350181) (lf 8265096213702441074752) (lf 33538393350181) (lf 33538393350181)) (node (lf 1486246157188972554) (lf 8117360100739585015816) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2056437) (lf 8191345257408394657840) (lf 2056437) (lf 2056437))) (node (node (lf 31338296188937) (lf 1135014320561684532) (lf 31338296188937) (lf 31338296188937)) (node (lf 864788446778294416) (lf 135799082319884) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711950549) (lf 792710505600253964) (lf 16711950549) (lf 16711950549)) (lf 16980599005)) (node (node (lf 52229017165851) (lf 837756401773658142) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 135800692539428) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 103362683437070) (lf 69825364418591) (lf 69825364418591)) (lf 3375385)) (node (node (lf 29140078338083) (lf 6641602571436743295004) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575611) (lf 8590590003) (lf 12953575611) (lf 12953575611)) (node (lf 15504007367) (lf 8117360113933724549152) (lf 15504007367) (lf 15504007367)) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3293533) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 6641602572536254922782) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421873) (lf 7305541231908302716936) (lf 106115691421873) (lf 106115691421873)) (node (lf 1117019166727536808) (lf 8781641058972081029152) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 792721505079361672) (lf 1026927927625547800) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879686285) (lf 792708304630841352) (lf 11879686285) (lf 11879686285)) (node (lf 6375989263) (lf 8781641045777941495816) (lf 6375989263) (lf 6375989263)) (node (lf 16712114389) (lf 1071960073998024764) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 1035937878545055816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098981675319574692) (lf 720660606197432346) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087635) (lf 8781641047976964751372) (lf 6376087635) (lf 6376087635)) (lf 8658083961)) (node (node (lf 8191210140627843104918) (lf 1008905282241953844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860061) (lf 999897535378866224) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 720660608143589402) (lf 70925010329693) (lf 70925010329693)) (lf 3260709))) (node (node (node (lf 891803995751907463) (lf 3457383) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 26940786647049) (lf 6862999537914772619308) (lf 26940786647049) (lf 26940786647049)) (node (lf 21743960136) (lf 74775380738056) (lf 21743960136) (lf 21743960136)) (node (lf 7449960551) (lf 8117459195324550135844) (lf 7449960551) (lf 7449960551))) (node (node (lf 3557007385) (lf 900827138461597726) (lf 3557007385) (lf 3557007385)) (node (lf 131404458762415) (lf 74775381041160) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 5903651734897633214476) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 130850474541136) (lf 2023639) (lf 2023639))) (node (node (lf 2214830093) (lf 1144037463741677664) (lf 2214830093) (lf 2214830093)) (node (lf 1466519) (lf 738678303241830432) (lf 1466519) (lf 1466519)) (node (lf 68725718605909) (lf 792721498568917006) (lf 68725718605909) (lf 68725718605909)) (lf 3252619)) (node (node (lf 106113677910161) (lf 1008922874427998292) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187741) (lf 999902483382517820) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095008) (lf 7305757414586021543962) (lf 123709958095008) (lf 123709958095008)) (lf 3506487))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416589993) (lf 7379562419573154644020) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 8781370829800298774536) (lf 1646665) (lf 1646665)) (node (lf 8657952849) (lf 8191201142220318539824) (lf 8657952849) (lf 8657952849))) (node (node (lf 10268893319) (lf 1026927928967725100) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 1112497969007476748) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038151) (lf 8191075021639542636556) (lf 14967038151) (lf 14967038151)) (lf 17114816699)) (node (node (lf 103914654638221) (lf 783712106733486108) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 1112519960582537248) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 846773490995822606) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3326221)) (node (node (lf 8265006124671490523280) (lf 7379508360984463310872) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808194401697964) (lf 135802974634054) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789605) (lf 1071941382300352538) (lf 15369789605) (lf 15369789605)) (lf 3195205))) (node (node (node (lf 918820095555379332) (lf 109964250185800) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351112876781576228) (lf 9298167925027583557696) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1695939) (lf 7305757404690416893960) (lf 1695939) (lf 1695939)) (node (lf 2023635) (lf 999895882890199088) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 1116999922454822970) (lf 10268893321) (lf 10268893321)) (node (lf 417827) (lf 98417296834574) (lf 417827) (lf 417827)) (node (lf 16711852185) (lf 792710508821479436) (lf 16711852185) (lf 16711852185)) (lf 16980549821)) (node (node (lf 52229017165839) (lf 1134993977180651550) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751532957909018) (lf 90168543830052) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424395685918) (lf 1071965570347876366) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490073)) (node (node (lf 55528894308389) (lf 9371720694350722990108) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 999920069864292403) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 7305757417884556427296) (lf 131407143526599) (lf 131407143526599)) (lf 3178833))))) (node (node (node (node (node (lf 1161947396767301638) (lf 3342675) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 10773348927599370608674) (lf 9371756723147742019612) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325151) (lf 135804585246814) (lf 17114325151) (lf 17114325151)) (node (lf 15504023721) (lf 846764699466301472) (lf 15504023721) (lf 15504023721))) (node (node (lf 9961593097067773902854) (lf 126456924602470) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12684992677) (lf 9371954905720602493000) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 846751505326768136) (lf 14832738445) (lf 14832738445)) (node (lf 9224480056518695862450) (lf 8781541995173441486908) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828750302635278472) (lf 963877535526600768) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466515) (lf 135802302988302) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227720) (lf 846753704350023692) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023726687)) (node (node (lf 52231030431759) (lf 864785696119324716) (lf 52231030431759) (lf 52231030431759)) (node (lf 138001394393243) (lf 846773494955343920) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 8590589966) (lf 140202699612375) (lf 140202699612375)) (lf 3277083))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 11342766243) (lf 9371720695450234617886) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 630578723212591112) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630370142700265570) (lf 7305703376888051138596) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 1812127763) (lf 878294296783290396) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 1112492471180820488) (lf 1433647) (lf 1433647)) (node (lf 130856783569094) (lf 693631310173945868) (lf 130856783569094) (lf 130856783569094)) (node (lf 16443547861) (lf 8191345269503022563398) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 1117009268907638868) (lf 1286173) (lf 1286173)) (node (lf 516119) (lf 806241100657721370) (lf 516119) (lf 516119)) (node (lf 14967087323) (lf 720660604922314766) (lf 14967087323) (lf 14967087323)) (lf 70927023611969)) (node (node (lf 53328528793629) (lf 864793392700719162) (lf 53328528793629) (lf 53328528793629)) (node (lf 33538661785629) (lf 96765613596720) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 7305649328194964455450) (lf 70925010313297) (lf 70925010313297)) (lf 3391789))) (node (node (node (lf 1188989885655097350) (lf 3375473) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 92919941079177) (lf 9297996777246626889772) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687899719) (lf 693629114774667272) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735087) (lf 999889283538616356) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243039678521868306) (lf 1135014319085289502) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 26941189365801) (lf 135799081385996) (lf 26941189365801) (lf 26941189365801)) (node (lf 958549) (lf 693631313797922828) (lf 958549) (lf 958549)) (lf 1693423836756623416)) (node (node (lf 51131384602653) (lf 1135033563021803622) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023591) (lf 846764694902824992) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 999887084514967566) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3178761)) (node (node (lf 106113677893777) (lf 1144050654458658936) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399599773) (lf 103366106546236) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913024035) (lf 846761400931418138) (lf 6913024035) (lf 6913024035)) (lf 3178813))) (node (node (node (lf 7379454317793767399558) (lf 3539325) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550774947) (lf 8265042163909842763828) (lf 12550774947) (lf 12550774947)) (node (lf 1477224663142154248) (lf 8117306057544056471560) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 202318730346544) (lf 8191246178216592326704) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 1253401) (lf 1135014320159031342) (lf 1253401) (lf 1253401)) (node (lf 97318390276241) (lf 1112511163147206668) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711868629) (lf 738667310071709708) (lf 16711868629) (lf 16711868629)) (lf 68727731888189)) (node (node (lf 990879889489084556) (lf 963856091828633628) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622745) (lf 792723702357032996) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 1071953475719790606) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326223)) (node (node (lf 15235063971) (lf 6641539521041959993372) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 122052099571763) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8117306070738196004896) (lf 1892455) (lf 1892455)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 9371810766343270563868) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738222010401) (lf 135805658988654) (lf 35738222010401) (lf 35738222010401)) (node (lf 16711983305) (lf 8781541979780278698016) (lf 16711983305) (lf 16711983305))) (node (node (lf 97316510998665) (lf 878287699444989976) (lf 97316510998665) (lf 97316510998665)) (node (lf 1548461) (lf 135802302988339) (lf 1548461) (lf 1548461)) (node (lf 6376005711) (lf 8781541966586139164680) (lf 6376005711) (lf 6376005711)) (node (lf 8121131061) (lf 1071960072789819452) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590831888008332066826) (lf 1116999922857476160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074917) (lf 120952453488654) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867253129368) (lf 8781541968785162420236) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1148555360443678942)) (node (node (lf 122606352326811) (lf 1116987275252531244) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 1112497971423395888) (lf 1548349) (lf 1548349)) (node (lf 8265145767599913156766) (lf 1071978764487606286) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211553))) (node (node (node (lf 4764852231) (lf 3375461) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 8265006123018195828766) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305052832) (lf 792708304429236232) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16913301708) (lf 8781442902787499622436) (lf 16913301708) (lf 16913301708))) (node (node (lf 945853788618670227) (lf 954870333855924252) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 61026049777679) (lf 74772159815688) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107619411) (lf 846753699786244108) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 999907977518104646) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 1135024766928781398) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515699) (lf 84667764465690) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 891797393312530446) (lf 14967070931) (lf 14967070931)) (lf 8658034785)) (node (node (lf 53328528777241) (lf 900825488254632000) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714830349899919687724) (lf 891816085010481203) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12987084341976450695200) (lf 738675009874329626) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309873))) (node (node (node (lf 84122371432583) (lf 3424627) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766217) (lf 9298023798844391161900) (lf 11342766217) (lf 11342766217)) (node (lf 12027736550504451858438) (lf 693629117995892744) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 140203773452463) (lf 990882086565675044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 878307491728326696) (lf 2080579607) (lf 2080579607)) (node (lf 3288719401) (lf 806234502648332300) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 693631317019148300) (lf 1761367) (lf 1761367)) (lf 8389615675)) (node (node (lf 51131384569869) (lf 1144052856904466556) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 1112497970349654048) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766813) (lf 846766893925957646) (lf 139103053766813) (lf 139103053766813)) (lf 3293449)) (node (node (lf 123705863905425) (lf 7379400274593406222360) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557073053) (lf 108859637760070) (lf 106115557073053) (lf 106115557073053)) (node (lf 1035953273856082082) (lf 990876586591518746) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3326269))) (node (node (node (lf 221195) (lf 107212585435160) (lf 221195) (lf 221195)) (node (lf 12483657890) (lf 9372080995515052818484) (lf 12483657890) (lf 12483657890)) (node (lf 1646729) (lf 6936768480020026228744) (lf 1646729) (lf 1646729)) (node (lf 811059) (lf 999895880608383024) (lf 811059) (lf 811059))) (node (node (lf 2214797321) (lf 1008913530995081268) (lf 2214797321) (lf 2214797321)) (node (lf 797232803100295312) (lf 76974404296716) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711868617) (lf 738667313292935180) (lf 16711868617) (lf 16711868617)) (lf 14020102025499227619388)) (node (node (lf 990895282853224588) (lf 1134992877669023772) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711688377) (lf 90165322604580) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 990895278289027086) (lf 53332690001951) (lf 53332690001951)) (lf 3277077)) (node (node (lf 24741763391523) (lf 8264852999531353325596) (lf 24741763391523) (lf 24741763391523)) (node (lf 4228341791) (lf 130853897093200) (lf 4228341791) (lf 4228341791)) (node (lf 13208400238163494748198) (lf 6936768493214165762080) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375433)))) (node (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 9150593952646429409308) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 6051162634893771505672) (lf 70922862469153) (lf 70922862469153)) (node (lf 136354878750920) (lf 1071944679627030560) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 96766755176584) (lf 878307490654584856) (lf 96766755176584) (lf 96766755176584)) (node (lf 11879686309) (lf 693629112828510216) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 1071931485487497224) (lf 7449731143) (lf 7449731143)) (node (lf 7852564533) (lf 990895280705208380) (lf 7852564533) (lf 7852564533))) (node (node (lf 102815008792731) (lf 963880284506996808) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 8590352398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 1071933684510752780) (lf 6241869907) (lf 6241869907)) (lf 9408965512754617893054)) (node (node (lf 122608365592731) (lf 864790094165835828) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064504349) (lf 135801497845808) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371950412022486253726) (lf 6493974574551758274586) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 7822194198753371848744) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 990866690986328072) (lf 1728707) (lf 1728707)) (node (lf 138553767592108) (lf 8781496945983028166692) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 3557007379) (lf 1135014318951071772) (lf 3557007379) (lf 3557007379)) (node (lf 12819243183) (lf 1112510063367127048) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 999876089398542348) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 120954869743696) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025421) (lf 1117015865977405536) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023609) (lf 990876586591281178) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 1071941381091704846) (lf 16846119067) (lf 16846119067)) (lf 3162371)) (node (node (lf 10625756967207516225564) (lf 1135012668878323776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899516968988) (lf 135802303152188) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025212065) (lf 8117360110635189665818) (lf 123710025212065) (lf 123710025212065)) (lf 3408183))) (node (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416524453) (lf 9371909854331165917228) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 720650712538939400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 7305757426680649449520) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5838725143) (lf 1144021519011135528) (lf 5838725143) (lf 5838725143)) (node (lf 4362477613) (lf 806241099718197260) (lf 4362477613) (lf 4362477613)) (node (lf 12618104422856248573974) (lf 7305631306099873546252) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980599003)) (node (node (lf 103914386186381) (lf 711654512695427100) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 990879885126164512) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 999889283538255886) (lf 139103322218653) (lf 139103322218653)) (lf 3244301)) (node (node (lf 8265006124671624773784) (lf 6346436649659320827928) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971885) (lf 1071965570347876403) (lf 139100905971885) (lf 139100905971885)) (node (lf 1603345245797105700) (lf 990876589007536154) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3522881))) (node (node (node (lf 1206988891270258698) (lf 107213927612460) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941055082509) (lf 9371900858127027437632) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 8191147077034557440008) (lf 1695949) (lf 1695949)) (node (lf 2007267) (lf 8781641067768174051376) (lf 2007267) (lf 2007267))) (node (node (lf 10330428900450345598984) (lf 1144021519816441908) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466419) (lf 98417028366350) (lf 1466419) (lf 1466419)) (node (lf 15101239449) (lf 8117360102938608271372) (lf 15101239449) (lf 15101239449)) (lf 16980598973)) (node (node (lf 18144022421519) (lf 864777999537930270) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 990882084149420068) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 108857020432398) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3408153)) (node (node (lf 55528894275619) (lf 7084324429206577840156) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575599) (lf 12013535312) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 8191147090228696973344) (lf 16040911047) (lf 16040911047)) (lf 3195211)))) (node (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (node (lf 6912548903) (lf 7084324430306089467934) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 630578719991365640) (lf 106115691421857) (lf 106115691421857)) (node (lf 136354878521512) (lf 990879887542419488) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 806241099449761800) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731087) (lf 990866693402886152) (lf 7449731087) (lf 7449731087)) (node (lf 16712114357) (lf 990900775847329862) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590655615122) (lf 1117002671837872200) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 466995) (lf 806232304564568090) (lf 466995) (lf 466995)) (node (lf 8255168603) (lf 990868892426141708) (lf 8255168603) (lf 8255168603)) (lf 70927023808609)) (node (node (lf 999903581619609754) (lf 1026919680751468596) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 35738221977645) (lf 999895882286219312) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051105) (lf 8117288053041151606810) (lf 53332690051105) (lf 53332690051105)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 7084360466799689891884) (lf 31338833158153) (lf 31338833158153)) (node (lf 21744091208) (lf 5903651732698609958920) (lf 21744091208) (lf 21744091208)) (node (lf 8523735147) (lf 8191246171619522560036) (lf 8523735147) (lf 8523735147))) (node (node (lf 5704491033) (lf 954870333990141982) (lf 5704491033) (lf 5704491033)) (node (lf 16040452263) (lf 98415418540040) (lf 16040452263) (lf 16040452263)) (node (lf 6241820755) (lf 6051225687487578062860) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 8781650099156684619868) (lf 2039929) (lf 2039929))) (node (node (lf 4093911069) (lf 1117018065000661092) (lf 4093911069) (lf 4093911069)) (node (lf 1564839) (lf 1112479278651703328) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 846764694902669326) (lf 68725987057749) (lf 68725987057749)) (lf 3260675)) (node (node (lf 123705863954577) (lf 1135030261064368224) (lf 123705863954577) (lf 123705863954577)) (node (lf 139101174472891) (lf 999902479355985980) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 846761397710192666) (lf 6913040483) (lf 6913040483)) (lf 3522871))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653513) (lf 7822284277342989189172) (lf 11879653513) (lf 11879653513)) (node (lf 5436416071) (lf 720650715760164872) (lf 5436416071) (lf 5436416071)) (node (lf 8657952817) (lf 8781496952580097933360) (lf 8657952817) (lf 8657952817))) (node (node (lf 10671546515) (lf 1116999921515298860) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 76971183071244) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 8781370831999322030092) (lf 14967038103) (lf 14967038103)) (lf 16846119099)) (node (node (lf 121506840682637) (lf 810733704497758236) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639529) (lf 87969520574496) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 891809487940616206) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162383)) (node (node (lf 1335331) (lf 9371756720948718764056) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 120952453726259) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2007269) (lf 6493992592248802672672) (lf 2007269) (lf 2007269)) (lf 3227973))) (node (node (node (lf 918828891648401540) (lf 116561319952468) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686309) (lf 9371954901322555981888) (lf 11879686309) (lf 11879686309)) (node (lf 1794255) (lf 846751502105542664) (lf 1794255) (lf 1794255)) (node (lf 2056419) (lf 1071953476928258096) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349897) (lf 1135014320964337722) (lf 101715631349897) (lf 101715631349897)) (node (lf 417811) (lf 96760446189582) (lf 417811) (lf 417811)) (node (lf 16711950537) (lf 846753701128798220) (lf 16711950537) (lf 16711950537)) (lf 139104664395965)) (node (node (lf 17044242358287) (lf 774711504548495400) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819341499) (lf 98417297588260) (lf 12819341499) (lf 12819341499)) (node (lf 105785658223678075989245982) (lf 108860241657870) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522841)) (node (node (lf 55528894341157) (lf 7084360458003596869660) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 1071977664975962163) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 846764696245076000) (lf 131407143297191) (lf 131407143297191)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p38526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d843f480470092021c044844b01a60fc43d4c21d0f51410e36c826ea08301b43a48761008e021c073817103a940e60199038a07f179c30d503d8122121c0af903b8506020281ac08d206940e601a834a9f5b121c7d64eef81ce07523d4c049008e0d7477742b3865a1ee442d87a9056540de25285270b6e163a81ac48702be40ce00f807c8ea31f443a8503182aa3c82817c1831d1940b6153826aa0570404034c25f00cf019c0048068a0530ae4135425785b206e210bc2570695083e10b800d041d409e2948686a04b09841a54ffba04a050c7fd502599b204dc6ce5023861e03223dfc32d0fb21efa3c1c8610f053d067a0813b028e36727a0ce13025a373a40bcf41102d4086310861f0b92180280fc02104b2085a80ed01d19aa330c0978d00a03b407409581451b81407670081391b31406e3a4875590c21d5280cc4370905405e07780469dab0c0c76a50159212244c38f890ea02711c42628549087a206e40d88450fc1404636d87129feb0db47fa8106a01f403c0a1812d028e3322807d00f029e04ec65e500f99b604dc6cf438d86060e32806c781018e217c3b4500b851240260f2826e9077216c41d500782920534689500583b207541b6842aa007105c74850018b563a42426c84d0ce13ffe00982109ffb104c70c4ffb825a331a7fcc4bd0ac93fde3a4876b90c21daa7fac34108513fce1bb83ac9fe303243b6c8530ed93fbe42c882a9fdb1e0442f87da901b216c4064feb83663fa63c0885f0f193e1e2938f868f2b1f443ca4fe7882206da7f2c4bd013e03227f1c3ad1fc30ddc1384fdf831e3eba7eec0a301893f6e29884829fb300642414fd786ee09ba7eac53302413f4e0f582709fa31c342c948a5914a06f44554fb980463ee27e7c4831f9b10e43434fcb861e0eda7e4c52709053f1e1448f269f8b07941344fc383ca08327dec1511f7a01f23e4c8610f913f062ce85469f7f0dac2154fbd88f6047a7ddc01304e13ece00581229edf008c0f28fb28f9721143e5475d8fa21d72239c47308e23dba7dcc28901051e4e42287929f6f218440b4fb584e2006c2414fb3851208327d8c0d710113ebe299811e9f5b057c03e4fab8d7a1ae42cb4fa98d7a1ae42c64fa788f211dc2358f1a9f4b079400e4fa38bee195a7d0c0750ea6217c3c081311edd3e7e18482129f3b0e0c0904f6982563b1c0518f688f0f21143c34f9b9a8a063c6994f9983ca08427cbc307060a00723d7c8270f5d3e56402881f095611c42a24f9380163e4624480829f1f12142414ec780d604f40394595843e3b1a2c8c59508fe16423dac6b908021ed2389c6b90e253e360238f8b8ebe217c3a34f8999a604e46fa4f878b6e158a3fdc7fb08e93e163ee87fe9f0701d47c0c4ab1eff1d743e888049efb0fec215474b90a61d2a7bdc4bd0ab93de60a28db686f70bec1bd4f77866a0cc40cc4f758a42060c0874f73868210c27b8c1c7085d3dbe051810e9edb3d8c03a4f6b8ec21f7643087dc9ed3043c7b3cedf0ea53d96039843d1ec71d743e887e4868b0d140cc48698fd6214c3b148678d663b1a3ebc7d70fb2219a3e0c8690f813d861a081069ebf17643434f5d81ae12b426a4f5b820201827acc4dd0b1d3d5e08081d69eab132434347b18d5e0d543d84f538992157a7a5c4050cad2026357868d1db21b147a588089ddf09041968eef0f413d46352831a9e2706241968f130f153d3e0a68cc88e1f1ae436a870e9e9b335c22f8cd8879b0c041e683630d4a0c627a5c86910a91e9642587a48fab1f5442cc85b10b13d263508702863b0c0418e485786be1abc17c868f03f21ec636283110f62215a0cfc4070331066e0cd8341033d3d1e09a8cbc9e8b06d47a1c7551e8321843c74f3f8d4a1c0a79ec3fb08613ce679c80f68ef3216c3bc4f3b901e20f6425883c8f6321943d847b58dba1c4a3a2c7450f6a0cb241bc869106d3ce63bc885b0fa93cde341834a8ef70d7412280f70f4a212c3bd4f358d520c6a799c46f02020192555c45f15551df6072834a8e871d0c3be4f3186061ae436e8686862f0c0418b431b86020c6a797c6cf06f30bec1bc4f2d90d22022795c6d50e213ca660f845f18393c9e0f2826a9e4b031c791c7e10edf21143b74f218a5a047a18ac301062910ce1968eef0fa510be2198331085d3c7e53f873115113c761fd87129e37137422a4f1985461224011807e8fbf214c3ef4f17867e10aa26bc6b509ad3c5619687a91e27216c3dc4457886a115a788c29500fd08ae1b8830701b208aa787c0750e7b1d5c39e87df087d3c363ac8f0b908a206a784c4b30d0d3c1e21f82071e0b1f8c3cfc8270f3d3c0e297868687030e040c6811c9e030ab477b4eff8a66120a76dcedb00eb01ac03a4efd847a3bee2308ef98052012277bc06d01113bd612f80629de70db42184ef189a619c4405886510991f9e42f87e69ddf21a43da4eed854e0bba775c0ef03693ba601780889dcf09640314ed7880e1b5476b4ee58ea63b8e42f875e9dc303e41a54edf90be1e0276ec78310c21d8276dc2030f371d5c429879a9db312b42694ed78d721614389422b8d7608ac1a54ed588021b741c64ed38792156c0b74ed18d72193c11786009d9f191411282b29d9b16fc2eb4ecb80f2070c0b7424d84ba09341a54ec9869e0e4420c4ec78b7e17b2360c6af0d81) (ReplayFast.packedGroup 6 0x38cc6df80a30a3601bc2448027211e439472c823d21be4244870848b093a3a3c74685f7216618d43719012a1cb122404882b700fe003413790d3871a1b6431a41f588c2434c21e81f50fc21dbc06450e385963bda870c49f20f9437e01380a30ec21d8c3c1874b022620d402483771d1a11741378013106543762e88632a1a700a423087410fca10f2846c75f02a236fc051815f1d16146c13981271e3206ec0e48d6d004e4164805908d07fa0e3476a848b093a1b7c2c98e8c8ebf1d7c6b6508b8a421fec3c4810e8ebf33fc13981270ebe434c13b8e5920520ae4009800d04da422c04982ef05e20714030860d0cae195425287b4a11709dc72c82b918fe01cc3ab874b0fbe433c84550d384e6049c71990d300e61d4c82c81e51dc63b7c153826f1dd20ddc74087812176027c08c8e8b1b7e436e28d8112a1a738cc139812718fe01cc01387531dc641640f282a704de216c77480850916127474081711d1a16e426e90cb8b1e164408d8ed48ebf33fc0358273024e3a3c24f90cb1c6609dc72c90d3012601cc63f885b0eae1d74153874b0fbe09ac867801300363a043af8e8b08d220cc74685150c821fea869ccff219638cc13b8e591d1e127c81590d29dc314542a240ff81fe3b8286cc7e521af1d7403950bb886a049c0aa8dbf014620d485d50d588ba3d6a869c2771cb209cc0938bb3176e31fc42d8073054e1d4c3ab826b1dc61d2c3ef8017002607a482e8171219e3a0417782f104ba10840e2834b21a3138407250cf88c23be4866c1fb087d432e747849f04e6049c82c81e5054e09bc42d83fd2192094412382c2a1930084863c5e1042143162f08632a187077c13750c1854e416285fc3fd0719216e63f885b00e542f63518702a1773a3485cc527216f12847c7502d805e01ac03987531dc61cdc77b81df205942d6262843ca167117484950b1a14a42b2857c023052a01ea856c0a3026a043a855cee3010d42a63c38765010d429e3b080869ebb16ec2b14f27804e1d243b08ef7054e09b47938e33213e3d72852cfed0981428e0088060a1430a0c8144f5d9dfa3d74740509f894a08f477e80491d02117426e909d8bee114a84dc7db0a361eea77fc4a51dfd42662898515090612947465097854e3bda84ac0370039424e26e8452a123028c28d806d211e0a9c77b87610f061ce48348fd783be3f5a847c26b04da077c1bb873b0f0a044a846d00b1e4e0a9c1bb8ef71dba044a845d0611d0142260ef8fe0a10f414c21f50858ec21e0c841c0a3021d42060808066a0ff20542a2507d804e3c022edc1e70bb541be8378542a0f711bc28850798126076a83bc2b70695196e32d859120eb179c2678450a0e714543fd50718a360442219c4330835130626284428963130426880a5096103e607c885ea0df1674748506d8bce185a835c14b00ed41a628d90678146044a832c14b00e5418e8168ee8a08f1084823506189463e8a82fc2b50695417663f905b804e021a7e8c4a308a9176e2ed8fa78be6173a7bac8331d013da60fb87368faf009c77b46f18fae1bc27b2c5f904653d763da85f70cb53d6612c80649e3712942508e8f1d023b661568ee89d93060c41a88658002021a431c1710212060c76a8e8d0b6e149c252859290c317dc22b485f8496096c1a5485b804e1d4c429cee31ded213e250884e8f0300dc21a878090a33b8c0178ee90e6e021c15382ad03be05c474784a5108609c42c986dd0719213e2938f58909b01ac7b2484b80de3da23d8c68f0f61210e2528fd090831ad47ae483580de3dd22cac6b30b2920ce2508f1a8bdf1acc2f745f18d6617c22f5c6b30bd517b635985ec86fb0bec1be44d38d6a134a363c6b51db11abe35786c68d871abc36146c58d5e1b1226ac6b509a91c263588708822b01bc08a410d80de0432089c06f022504460378110821f01bc087408b80da022a188c2f9062102160368084810f01b4043482d87ca3b22039c06b00e501de03580768fb300dc7d347ab8fb21eaa3bfc7d90efd19c642d86708f6f216c3db47d190b620ca3a0c7d10e811f3e3e887ce8f131f443c447738fa21dca3b3c7d10ecd1ef643087bc8e73218439c479990c21e62408c82d102120c64258834904f2194426482190ca218a403c86510611f0e43287c28f4f21943d347cd904e1f3239dc8530e751fae42987ea8f77217c3dd473790be1cda3fcc85f104119c642786708fef214433846279086189a3fac8410c4d12c640384b088eb1fe423a47bd8fee11d23ddc7f508e90cb63de832c8f731eec19647b78f720cb239fc7b70659001e39f80068e731ce400347418e82001a39dc73b000d1cde39b80069dd312640368ee89e571ae47954f1d8d723c7222dc43508b5114e21a84528e2f1ae438b47118d721c4225dc43709751c5635c8714815f0c1c057431986020c62300c6bb0c01116621a845888ab10d422a45cf8872173a271c6bd09c541661458f26908b12f42af4825908a20927d0c06b1f41415e00b82670245415613f8f26a0a71f743a4505184fe0842825d04b0879409e25184829f4b14ac813478180423e923afc1551b7e028c0358c7f00e6009c3a9885f0ebe1e040438f7502e23a3429385b7209f12847ac504d83e20312825c0bf008d412604884872075411e2139038a08b024c815c46f20550226017806d0e92)) (q (ReplayFast.packedGroup 6 0x128c7c742e5890a31fc01381c517662edc2dd90eb1e4e01d43a98ee32026157c2b184c909961bd434385f50c66186c30b82e705ca13f40ee50138a4e14b47468dbf1ddf127480946398b9612146b6904b18fe33fc0e28bb3176e178431c8e59012e430477785bb22361324265911d0ec21d5403a827303ca18dc890c6f5223f4464343511da1c21f5c87fce8f091612742fb90b31d193bbe5db8bb318fe009c0e289650b76446c25e843d0fb61f940988ee30ea236fc02390ff1ddd446e2f084850abe159c29585290df61a1c0f391198bea173a42dc0170421172e67f8d6d209631fc74084610b96396442d8e3321df09dc11e90ef1df1216e42d8e808b973a0431c8e3318fe42dc2e54639890a178412982970c72445e310820f0df644561b48318a2273b8c8608ee890d311344348ee8a09711a482551118bb643d2887c28b04214436295852d0719442e13b823d221301d480d8048a20f127c3eb9105854e440e142826aa20309cc03a50ff82e2063c82e849d1d19433e24285e50bba433a87ec1831b7d43ee29a8686a097412c6b650f98b7e087c2f6869521ef20e440385d6a1eb121431790f38df6406637a8fa520321a1a875c4850bbe1764867cfa50ac6157c37a8f54a0973a0422e8c7f19fe412c85b90cf1d1e43ac86550f184ee3bf4877d01b00e943ae67f849918fe00a40e285bb21d6396404b8277208243b63aa8074a1d7126463f8029216e021c0b88ee9054e0714142902904da005c4318f211b7d433e22e90e11cb2172c865ce8b2177052c262884ca16f1d843b1875521331f743a58f53a19e01d22e5c5bb090a07145d98bb71dd20a9c142826d04d618cc31a86d90b96177c3438fa51ea5412e719885ba182126463f80290fae216c3b087630fba1d2c82550138306021a793c2730c6521861458632838b3c9c0e2865b8912007c272c08d09670a4403f4433896614c434341c59e4e196c01b90131ada071474781f5894621820e2c4e5054e3c9c0fa812719fe01dc3a98edf0cb642dc71987570fbe1db4771875b0f3e1ebc0d18bb1176a42ec24f8e8b038a024c0458ef7219639620e2c1f5024e33fc03b87531dbe196c85d8e8b093e13941538f27216e38cc3ab90130eda3b8c3ad879f0f5e068c5d88bb5038a39640458ef700060004016802b086608d484c8066838b3c9c67f81f5024e01dc3ab87df050a097c0e282f489cb35b479381f5024e33fc03b87531dbe196c85b8e330eae1f7c3b68ee30eb61e7c3d781a317622ed485d849f1d1613940498e59055a022c77b90cb80060004016802b0866130426281fd019110ce16d82010cbe0fa41a7843289cb07d40938cff00ee1d4c76f865b21763a2c24f8f270eae1db477190c91cb20ab40458ef702e20004272909981ce264e26280c689cb3c9c67f81f5024e01dc32d80372026432472c875b0f5e2ecc5db806100ce002c0068235049e0984138816d05b60e2484c84090696264c0ed84e501c94326142825f05dd42de21a8127051641640f2878104de027c08c837707fa36fc1c681130dbe148428d8e8d216e3a2a32dce810cb635b284cc4c51d1616ec21581daa0e70a2c784c1e504b2432232dcf2719fe07d4093807702021d4c3f38ee317662edc24c802f20e639640438ee902e20a9c1568e8f08de42640e490cb1d1a129432d86570e16179c2f98451099e1424287858f0d3a3c22865c1f5024e33fc03b87531dc641cc72c8ee9054e416471982ad093200bc04387591e161d5c3ef875d00d62ec45da90caa1d3133c2845099a0e639640fa812719fe01dc3a98ee31dd20ab474787570fbe0a9c82c8e331e4e1f9c24c802f08de021c0b881010eb23c2c3ae806b17622ed4033826121323a34865c1831b7e055474584c10a2a12c426285d30baa15243dd909f8d9a19c43fa5099894a16e432d81db0e1a10aa4aac43d12aa03044cc502f97662edc009903904e210041c486591b7e12948175073a08a3c9a809c46b1e4d07167938093038a019c22e90b48ddf15242a2859d0ddd3c9e63f8f2702be3a2c0a88dbf0a36028c0378489024e35b401390731d0210d41489013211e402c84883fd071a122c36f8482a0e731fc0138f2702be3a2c0a88dbf024e126414890909e4f31fc67f8f27050a39641458e3320e63a040fa812700ee1d5c3a587531dc635b401390e11d1e128c84f8e8d0bee127432b82a710b541ce0fa812700ee1d5c3a58efc8ebf42643af862ea05b1b8c3174f2799fe41cc6b68c7f03ea049c03b8757205a3a047d18e5909461d2c3a98ee30eaa009c793849d1d1a427c2dc84dd1c6641640f282a704de02140b890ca9f47128c15c8fa2a05b18ec0fa812718fe01dc3ab87df0e961d4c3f38ee308c210fc6b68c7f00522ec45da84991dd241748168ef9008e113410e83f101aa0d74872c7b90b2941ce67f8e8f03ea049c63f80770ea63b7c771875d21ca3a046b690bb093e1f5c74582a704d6004c3209072a1cf100436e8716a1cb07d40938c7f00ee1d5c3ef8461087a10fc2e88633090a13147454f5f8bbe3d7a86fd0dd087d41ce21a806b08d220cc746849b20e51fde2eb88310fed423623b86328f7320f43dc475f8dc615220fac2730ebe12240fa801f011a01fa0fac75f02a236fc051806f02be3a2c139812718fe423471984c503ea3a046b69013886a) (q (ReplayFast.packedGroup 6 0x36fc0b5851b02e6458c0888871021e02147408377014e0a9c1f684dd12ce135c409918b08ba3eea8c5c047009203d410e87bea3133fa40da5187806e20cc746849d02fa167c28a916d0af215ec04581b5036e1514016802b07e60d6425687bf102613527ddcfbb1065461628d81732152043a8c1c013042545be3a291698f4209128a8c38907161c424b6c1c5012a31fc6ff8cff0fde3a2c8b18dbf005e051403987531dc645b474685330932021c0b887570eda1d2c0358bb101de05bc022811f12a2027c05481070e6e031436581f10f6225b2809c7bf10251fbe0e287ef19fe04f46ff47ef99fe45a48a881c51bfe01cc3ac87930eae1f7c3b687531dbe3b8c2428e81086a2ec45da9013004a0004016802b004e20cc746849d02fa20d4045834f1b7e14b48b7843f23023a3c15887450fde119a8c0c435204d45be2e881f522dd404e2428435038a37fc809916d1d1a12842da84dd0b1e45768ae917f82e2021a8bed16d036a45ee3c98764869f03c40d9834f018945e6010806100ca094404c517780760d2a8bac49f0bee3a3a8b6c49d22d945ce0b9847388e6021a8b8c0a3018d45b60be8086a2d307146ff8cff22d23b1c24c802f22da07146ff91631b7e14b4242806b0ea61d5c771876d1dd2021c860817102fa38cc09e8f211d1a027c2da855f097a3da4221516d838a37fc3f2875d1d8d45a60e28dff22c636fc242802f09322ecc5db812700e61d4c3ab8ee30fbe3ba4043817d1d1a45a48b6916f9d1e0ab431c8e58a2db12142528eff22d710e487a51698b6a14b424285d10bbe176422184bd0aba1bd434380ad22cf136425d5165a29e1d828b1c02f093205cc0959161810e457e7728072a0a30794828515188d245428aec48b0905454667f91511d01456e0778950a2b3005c135515788d23a028aac027008d1cf639e8072a2a300bc8a8845d038a37fc237901718fd45460e28dff0e92453e3aa8ec6a28f1d5c87fc74b202d07160e291471d1541be135826f0452099e1fe82c2838b35b41338291229e4544740843504ce122422e81c5001220cc7468515098a003413582a721fe1d843ee8fb70982174431b86e320dd07160e2826722a712248a050ff838a099c244914918fe0b9472c802722a23a0487090ff1ded45460e28267091245242308c7ea29f35b40e28267228638cc1728e590912452463f823d004e01248a6c74922971f7485a5149803e023403e514784ce07142448bb3176e16ec87586330522099a8a2c5f70c35450e2448fb8a2830a44041503b85220202172c489012240ea133c2e50202099a89fcf63098144ee03991378ede1d62890c5fb08b140be3b687848ddf09dc03a42679ada0b94377803704ce3a023f8c4a309423a3c74682ad22651bbe67f82e5226e01a472c87f104b238cc13b80750eae1f7c01f806b227e099c7408435205e3a2c0a584c509821754377502f99fe09dc03a87531dbe121421a913719fe07145d98bb7106616ec74690eb223a36fc296855f0ac6132c2648fd38dea1a1c431c5f50ebf07ac2e7426785ca44dc0348e5919fe1fc412c8e3304ee01d43ab87df0eda1d4c771875b0f3e098411a806b038a12640178ee9010e0a9c0b888631d16052c26284c10ba23da404f8005014608046df80b3023a272444782670ebd3da67b480c890c707145d98bb7090a404c2dd81d70abe158c26584c90dea1a1c21583f51fa51fc667f82e5226e01a472c913b1c6609dc03a87570fbe1d4c3f38ee30fe2009401b8e8109323ba404382a7055a3a3c81786cb0c3e18842f385d108a2110c26784bd0a191fc6172913700d2396467f913b1c6609dc89f80750eae1f7c01f806b00ca002c006800f10c63a2c0a584c5098217442ea875f0ddf3a043ac8f0b0ea6119c41987f11d1a208424e85150dde1eec36685488ebf1d6478587531dc6071424c802f1dd2021c15382ad02e23a3c3af827108ee11ec32c811f1da9218e007800d19fe09dc03a87531dbe3b8c4318e81090a44dc67f81c517662edc2dd90eb10663a3488e8dbf0a5a157c2b184cb09924482431c00d0016071424c802f1dd2021c80982a7055a05c408f8e8f1b7e218c138513f99fe01d43ab87df038a10f485d84bd1d1612142dd855f0a26149c2968e8d1b7e44f60c18fa0a27700842f090c100ca004c01b82111d0209cc89cd0ed1dd101a60498068a26f11bc1725135856a09aa899c49d0306022a898c3f7085543b68768760a25f18d424186e30a261522896c6a9063944ae0ef9129850a40a288ec0a3026220d2888c20d0422179418c50cb889a0a9c2f386568ddf1454377504b9f4a120a2e5c5e122210b9e2e8843e85cb412c63f8cff1ada0b9474582e71d02172c72c90bb225244722e5c2e71d023a2c63f90cb0b9644a63b0875520c9449e34c8702a24b14dc1c581228b97172c74784a30bee195c85982a71d1a441e24e87d68b9710d401381c5093e441c0438017002605c4419828503d63a340c18dbf023e11fc23d85cb0bbe18ca891c6d90e0543f611a80488c730a1431945cb886a2ecc5db883308aa3a3425b849d0d0e021c29b90fc85cf31fc23090ca85cb33fc6b6904b18fe172c31c8e3305ca396413b82e700ea1d4c771911da1c2447474782a720c1446e8708f8b00890b9e7198e59047a10d401380490e8e3b8c87090131d1e) (ReplayFast.packedGroup 6 0x37fc6df80a310a23a343ec91851d1521460e28dff02e6126401790a9176d1f666df80a31ada1264036808504ae007c0e28dff0a4e16d41938e5910a2429c3b487db03be1f640648443061207dc2e88e3313d7096410947d9838a37fc6b68dbf02e6028c01784990a4e021c3b08783021a429c0428257003e461c3ec80791fad1f662598084864f0214510825685930b2412b83271d0202140e28dff090e3a2c8e287d91d190b266b683271d02095c0e28dff059227ac74591c51d1a3c6e01b843508d620ca780c0851443007c8d349eb864e3a0421a808504ae007c0e28dff02b214b403e808f1cb227ac746849d02fa288404582ad204e3a3a510c257010a007c03e808f1cb207148018dfe93d7095c042801f02b201f40478e590a5a0c9c74084351e36120a4bcc49f1e010b266b68257064e3a0401b8435010a07146ff8dbf02e611ac4198e8d03362edc4f587870eca25e404780792266396451082c9085e28b2193c3271ad9471e243815900f9471626290b5103645d2193c0850912095c04291c5011e396424c802f064e07146ff91c723963a2c26290b5236a1f6c7468ee30a663bdc15384830036473e148826aa397095c04291c5011e39640178327038a37fc0ac852d23963a340be916d20071d843b287dd0f2610f425e9002a3970c9c296808502b200bc8e28257011e39648e3849923963c840b880870ec21f748e6c43d230f12f48c351cb8a5a3f628e3c085038a37fc23f8f1b1d1a05f48b687610eca1f743c990b5087a3a2c25e81592007157c2cc9003036d3c6e23f80851e361d843ee90b5087a3a2c25e8159230d471604284890b8d470e2d5854a8b8f021412b8379803e12ca193cd6d1b7e07146ff8bb1176a05cc24c802f0146429c04387610ec61e0c3ee87eb176e0434087844d0896148c29285c7087a131c413867110161f14269832706f14706004907ca16742cc06351bd805211848e151b38a5a120a8cec46903e942ce0008046a0fb10d423488329eeb1d043f2843e976f028c8264bb38dba10043884257838a37fc63f80ef1ada009c12b800b0012003c5d98e8b23764714746845d08c23dd25d9cd6d010a121c5d9848b093a46725d9cd6d20fa3a040428487004e07146ff80ef17662edc8598dbf02b214b4790812302e20ffc82d87630eca1d2c3c98047036a11742cc88330abe158c0d084c909961b6427086870bea1162859c1c51bfe028c0b991ad20b611743b08783106620d4746507d804e07146ff8085093211848d690171b7e1d1c0ac8ee31e4205c482d4257810a12248e08e8118fe35b401381c51bfe03bc8de8e8b23763a3425091c5216617dc8e08e81086a07146ff8c7f1ada009c07791bd1d1646ec74691c508ba20cc009801109ba128485984c5010a3a3c24f91b31b7e14cc83e82570136471c8e587610ec61dac3ee874b019613040228309046a07f41098e32a39714cc747849f20b605c48e4c12522a2165a8e3c02701de174430384c10fb61f8477187931dee416c0dc82a702e210241768079023d41f60e290011bfd095e747849f038a37fc01380ef238e396483e87630eca1d2c3c982570089471e8d28084a38b009c8e1d14d202d46f68e08e8118fe35b48e191bd1d1e128c2fb90b31d1a12748e291bf1b7d46f68e191c11d0231fc6b681c5010a127c8de91c588ba009c0e28dff00da03bc051817320b61d843b187650ed61e0c39c874b0f26031c062883503be01140da84bd06123a3411a81f10b32128485984dd1c66141c3018212a38731fc6b681c51bfe02148d691bda37a36fa8e0cc7f1ada009c0e28dff010a11848d690171b7e1d243ee90b51d16121c8dfc085038a46f60ac91b180fa46c404151bb82fa167c8be51b9a36a3a328dbcfb722e946d68ba916d0ece207a8d9c0a3230946c6141809aa35f009c8b951ad804e405c3a487470f063b8c8b951ab82e6416a8d4c283010502ee05d8206a34f023c8d2c28300fd429e037802f02e61ce485351a38be643d28d0c5b50ab9467e2428632a33b3f24746519b846a0802812c24f2049041608280fd06953f3e29384850b6a157c2b184cb09921bd47e751998a3641342cf907f9dbe41fa8cbc5271f1d465624d87baa3271dcc40f51918876242a8c7c38b04e1463600b809f04260c24062510f83ca443a8c5c527230f16d42af51758b3e3b828abc7490eaa01ca042c0851ad941760ba8521109541360ba8521021d3eee20482ec99ff413439b43ed827a0fb24b6c44d089e12542694967871204923f7c4351f1d0fb68a38072810b33fc3f78e8b038a37fc0a280730eb23c2c3c987530ff23b8c0428bb1176a11bc1f68e81086a461a1f6c1c51bfe33fc3f78e8b028a01cc3a98ee3005e45b474691631b7e14cc24c808702e2021423787570fbe1db4035816f023e002c008809f098a13040638f6901ce3d647194085838a37fc67f8c7f004e1fbc745814500e61d4c771916d1d1a1d6478587570e961f9c04283ed12da3a0421a84a109ba20cc229801112ce05c48ba905c92cf13742508533024a165c20086dd0bee1c421f6c1c51bfe009c0a28bb1176a1174023804901da03d48ab916d09323ba42258087043a05ec0d587bf1026134c36385170a8902160e28dff19fe31fc01387ef1d16051403987531dc645b474687570e963b7c04a8bb1176a)))) (q (q (ReplayFast.packedGroup 6 0x49be06b86c6a24300ec8905177807245da800c159200149b67648752a4d7009c1f6526988ca0212933c30f04ea27d2932c527094216327dfc2eb1f7d41ee080907aa4c704dc7645261804e124c6ffcdff008d3e060148461008d282624b844a93f3282492989f89417200c25549db87f2067419a842c939b282c4e680bf13b5297e7c0807293b702f452f49cd93b627324e5c30f1395497e05f923a93c3009c249905b1f1648ea4edc9db0186278292ec12b00e54276251909ca4b70db4216525983f607f41db4fd99fb2048a92bc4650955495600491829ec30db47b0842ca4a70ba4217525182e60432927c49923d5282e4e689ff0182282a926c4930955492e0c1905aa493052403952478292491613d8076a487121c0af8080a4831614918c4070e29291e2438163010529164c584a9131129060138f01009128f6051923102250e861878b6487270e4c5278a410722291a1c9c393148a0e6451f439387260e8451e523f8202025a3d5d087247503763d5883e81b3037406c801ca47b3e14255523b88ca011a91cc4931ded48de2498f8d804e3e3477b4ec99dbe3b8c24e8ec8a46b17647d252338d7a1adc28552318f0e1d6403b522f89963e92916c493011548ae7b6843ca45311fc913c6bb0d72194a912c0a32045488e0138048a44311ec041800d04dd487e01c8456a43b0524426521ba0a63bf27b5cf6b1dd1486605181332429485e7718ee8a42b44cc909cedd1069484681c8064a41f002c00480e4a41b1d4c03a520b804e42ae8558752a413054c8ee520782e2163a902c865021d480e01b81012403007c0468060a3ff052c8328f0d0a8947f68ef845f23f7452c3ff51f98a2a123c3de51f78eae1d543ef87ff087a12ac25e85990ac147d6017844ca3e71ea403a45618ac211ec2b351ad825246b28f8cf0b0a95469e00f91a6a3df1c1c2bd51ed801601f28f5c02f089547a683480c907321522856c51b2159479e148826ea3cb206c2a447cf8f9e207a8f1c789103d478621e881b0a891ea601387d7010e012402383f1019e0b1c3d451df88be38ca8eec47b0706476e09191d9802e09ba8ebc0290895475609c8072a35f03bc09480a3018e1da47718edf235d474e1c18122a34f12248d3468b8d161b028e8c6d5239b160c78e4709819e06ac07b46d78dae120a0bcc3f30e1103a60bc80e90369472e236803703e91b1622f84aa8d1f121c0af855e8d1b1a3c362438d87ea0e3220dc6a50db20e3419883fd20b20c5a1f4c3e908351066346872108313f0636a87128f4f14547e047a38122020213ec24104fa1e9c3d150b7a16e1f5a8dfc527094a120a8dcc59b0a2a15da853c4ab046e034c85351b1852a020a8c3c4a5204d45ae3718634a15f166c77050a78b36169c8454f0582a23c12788c0231e21422e33388490cdb20ec40685ed0cda134a813d16b09050d3e0148515069d404e0fe831104821ece3d287b28fab09043ea85d6a0070554800c52d0abd201e1538ee88fab201c3d144198d861f5420c4fd79fa23dfc7194fd1828a01ca6ffcdff09553e7e08180fb06953c160c781d49e0342ac3a34e8f8e761d5a746d0ab0ff93a2e3b388049d031ff4771905a9cb3028c8534e338b5212aa6ffc751100931fe01483ec838b124c0e248518fd6200212bc0a3211507162468d6a816f404c2694085838a37fc042825710a202da3d6cee30f5902de04280b718fe007c12b8127228136fe24e817d011535b67718516976b004403249df8ba23e7a4ecc08f215d02de12b8085038a37fc05b8851890e2142436c7610e2f1f7421e41f18932118482d8f6b087d02de6b68027038a37fc036803f04ae049c0428129028203bc6df8e8b0a5a21b47408435176a1f74747800b001200340118f21024638cc1ff8f0108ba20cc0fa8e8d034245b419a80db0ec60c543a58045047a39648928717016e0a0c135895313b20b8c4ef40b783e202dc39c49df83f2276c4ef87251d213c060e28dff04ae04a46df81411d1614b40778027024e011c3a38ee322da47347464e8f84ae049c04281c523612ed621a852d004e07146ff876122da3a345d8c4a1090521b612b81c51bfe050474581291b7e03bc6b68027007e049c24c8461008e1d1c771905b02e23c8400591be90a305047454203887e1f8c3f2879f0ea2080c00180488fe3174437186368b8f1b641c644b3891212ca2bfcf050405146611a82ee8a2f00bc24c808689c3138422a434f8a32145c230844b008e034c21e843f0896113426185bf1de10c9e2378066859315e4267845484af02142448d6d0592117412b81c51bfe171c7408037064e39642bf8e8d093a05f41a78e8b098a45d42cf8515102a3b8c3fc808b0af20ab42678fd11d1d0d3e1938e59069e21446df457f8b8e3a0478d8256869f07146ff8257006e01b4164845d17622ed405181731e363a3424e8bb70a421e1476f87870f0611d43b6878d0eca208c1a787f1226645b422a82ad05520aac01584cf0f7e15e42bf886d0b4a1b4438447d9855a022a2e3cd6d038a37fc01787d91fae3a2c26291b904ae02147808e590b8e400c3b087dd1f6e130414885d1098a07146ff86370dc640042a550038a66126401780851dee25e404382a71d1e05c477f80190036047c03c826a9faf1f64428c257010a007c0ac91408fb335b424c802f038a) (q (ReplayFast.packedGroup 6 0x124c993930924be3a6c2998bb0a4bf05f492f53479aea4cbc0a88e071fc2321c8d38e610912056474b8499005e021498487fd1dc625e4774916d1d3a0a9c74d82911dfe006c1355309a6124d063308e9ca6673f8464385a31e363a6a984d30923be3a22997cfe1190e007c8a953119e363a22984cfe12396321a92fd25f0a2a124c03687ff0ffa3b8c3fc8087011615e42bd8025005e133c8fc8e890c9611542518e9ca4bf124c7f08c8708ba12ac3fe8ee3010e00bc2358e889fc33a4492f8d07265e381c6ba930902a2371c05193111d2e049c013806d098a4a2424987db1dc63b7c39b8ef720d2077c1538fe0a623497c683932f1c0e057c9888d74a4bf497c2328e90a57b0a9c3eb525f978a3a428acc02720812f165e287ff0fba4a2425e875500e6049c9978e07026242ec6e38e970a5a16ec99b454d8a9a120a859c02924bd2f2612682f4978b4ccc9978bc5179242cc8ac8dc71aea124c25593411d2e4af49a187530eae3b8c3a587d7010e48ec02483f1043a05fc1ae93458f6e20ac2d75343826201ca95ec5d10ad24af43b08755090a3c9c03a5341a3aa1d5c3ef90b4a67f123c2cd84aaa2b34cbc70390bb1d2e16ec0aa852d1aea456491584bd266f12142af50b380d610fc39e87ab0fb61f94771875d0ea201d402480b10e8207bc8598bc517921ea46ba532f810a11949978d07266e0fb299dc4dd08d24272987c48f261d4cde0148e89004a0214232933f0eaa1ffc99d85a3266d4cfe997933d9d8e341a99dc4ab091e4cda99cc02722d94cde83e8e9aa22b1a7c88a53358a2a151a998c29721893f3621b8fcca65f4cbc7484eeb8f263baa997c4650ee63a5c243932f0b32168c74d85272662371c0ac855f097a4a243f28751202e4cce0138d74a66311948d68d74a65f119407792611ae92ede0948bb6a65b030c4ee532b895642ce2498d749f2b11c425547738b52119426280ef02823e543a8877321654ca60779171825245c2993c15902a23a5c2d48e06a59f4b3c7745325a5d61d1a991d16522d914661538518a643145424a87baa63f149c2db84a5250d4c7628a8548a63741946834a0b8a8a123c7858a0aa63312741644e8189263a0471953178fb61f9477187511dee4c561678048a003121c800457f8afe10fa984d3092622321a984c08503464c2422e801f011a4c4e22f8e891eb700dc7ad5311810a068c23293099c0e12248a48c8709120a44984530f8b4612aa986c46123d53fde0be849d0b3e14547fb52fd892638ca95ece9b25fa49ae24e8086a2b309cc95e8d0724d6381c01384850a5a4c3c9868e9d23023a2424c91591dd14c3e0aa852d0ec21f742dd855f097a10f2986c49f004e3bdc8acc087054e05c48ac9030a57b4c347038485235a4af46e38499093e14b474491811d394c36242815f2613450c71c87a32612398295ec027257a05c40b98dc7261705647c98f20a61308f401380490e921f74984827304ee341c24490dea61308f401380490e921f743aa80751a0e4c1e24493058522437a8cac515232945f60be917ca4df052c0a48c80a0ab137c2c7501d85724152807d00f20393ce62b7926e87d30894322886686b3033c1ac8f3907d14c0e02182448483087412053018d4a0c5a97fc251042110162028714a5fb35d40c18e9aa5f70cb43a18708a5f3124c905d20b00e51e6e3cd8206a5ef3a3c03a52f58b6e075a8abc02722ae0122979c5d10e794b96972810ea5e300ac01687b6a5df0fe421640a781a2029a976c3690d3e0c5a975c49921954ba61da87cb8f961d62973c7130ca5029e06780a725cb11c404352e3a26e01da970c7010c6944ee89d80c4a5bf220c00e4f7d86de3df2117c22f05853fde7fb857890531d9c41452dd879e10ba96dc3bb1da94b660b9812b22be022a96bc28d148d4b560b1829ea5a7056404151d38a5a474a968c6ff0d0d3e76296815b1f39029e05380cf021d4b3e1538fc6a49712749254fc9886a3f2214fc023053e020a7e2c3771f894b360148463202d3bae0a08eeaa563104c95852cb86e2098a964c4cf0af14b1e1b38314a127128484952c589ba49928e4c4dd0a6600448e4508181264202961c38904d14b0605a8738a57f009c95ed05b1f16405a95dc02b02ee021a780cf01008d4ae68a787fe9fff00247ff52b7892e49fa828c02120a13fde4148767010d012e0258ff701894ad6134801702454ace073859903b543fe87f88008223146c0b98110a5631ba41d952af890e056481952ad8152062c08f52ab930a25fc954c36506294a9e0a38fe6a54b0a8494152a38bca177434352a1878a083a94fc47b0c654a7617d83ef0f7d4a6e0be8a4082f705ec82d52998ba243ac093873c9fb30e0c13643878a6e0e1c7ec515d886e02b429a915d023d4a1e24c9286a0130a2c80452978c4a1fda94ac485237e404424152938bc212241518632a19700bc77187e721963bda948c2830912434e03f800d04d609bc15b90d2a51f12241528080a51b146c097810ea517050c03b528988ca10f2164c5150ff23b8c2cf916d02fa009416452878fce3b8c01791eb010e133c9035285804e1ea40fd8048a5070794940c38304dd49fe014844c908b049c4224ff98dc63fe293ec43d24f7206c2a152798bc218c293bc14521af151c86b881ea4eb02b425d52739ece01ca938c2d1036d) (ReplayFast.packedGroup 6 0x3e485c8be681f303e4597895da23a04c493940f99dea2f7c2428a9305ee14b44ae82a7056a0adc07c87610eaa01cc763812716a24ab40498e6092bb0a1417e82f91fb241640428b6f249209ec3ad879f238903e624e8a9305ee022c0b8817d1f3a2d44042809302aa40c40a4895d00160adc07c4ff99dea2f7c242843505fe0bec17c92b9091611fc25084a317ce291c97082ad0ec2022c899817102fa2cbc5a881551f3a0214924814904f21d6c3ab87cd0eda0ed47fc80c8a5733bd45ef91971f1e2f9c29692b925c22cbc3b09132a5c31d543c192490dde44740428b6f254a2cba95cc2a71f1e4164289852d16de2cbc13b913ca4bf0fdc16151eb8e023a428ecc7010c6d471686e8206a29f1bbc13b90db8eb61e7c7f850af890a4b827a5c25900cd15e628a85789d1f0e0c8ec811c9807191c2bd4bff8c823bda5f6c279229d2f5e13d8206906710d44194ba1827247547b38ba097870ae47ec4ba185fe0bec86d4b7b85fe0bf4747807296b73d2c3294b3980424bfa55cc7db087d291e5f68ab916b6291c57490af17fe2ce45d0849324be2dec3a987db0ffa4924039843d09562f0c09384bd0b324ae25bdcb3917422ae45ad806d05fe0bf439b802723d52ae65238ae916722e842498b7b00da0bfc17e8ec7027a1d4c3ab87591dc61db43c991c515721cdc0178bd71e36300c2d1817d036e022c20482a72593097c17652b98e02158292fc46523d7411455c50af948e2ba477ac2ff05f241942628ef4a08344fc8324ff185fa0be41034ef5829630267f887569673198c6044845887a211403947918eda1e42523cbed09260bfc17d9041024e291c77a8bff02b2057c59c8b5b02e642a40864ef5948e4104093806d05fe0bf492f40078ede001a523c027157200bc5eb9041024e2fb495c878f148e2ffc26291eb0eda3c6c40c90af1805291e0138ab9003e00bc5eb81271dea2e845f68b7b148e05640af8bc316722d6c2088173036e168c78d8c02a573410409382ff05f61dac3c191eb17fe05640af8b3924a22d6a820cb7b2082009c95c504197da2dec2498ef5174201b417f82fd0e6e1cec3a387631dee410495ccab92533007c7c8504188ca4c5277acbed16f6410401280271572023c00f807f00f6121c0938bff23d61dbc3f090b508ba3bd2820cb7b00da0bfc17e90411572023c00f807f00f6121c0938bff24bf1cdc3b491eb85fe0be48c3c4c501914106036904105fe0bf439b873b0ed21e148c35041892601b417f82fd08ca1cdc39c87470ffa405c92b8b5b0b320244820518785f6049c8e28b5b02be05448c351c585fe0be48d0c0ef01892dee5bd828517412dee1488ae916f60a3c5e14b7b84e62dec3ad807496f709cc3e6879f05f60bf417c828b16f608040a482d90759453e17d82f90286453a8c3cb3920d22ffa8a7c411075944ee17f82f92275409e014923a9ec747ec7194e9d891a118c93f4e9b8a4e4682748c52d02b61592744c14123890e060a9838081f33a2403080f900c53a2601a80331cc303fc42f80669c730a041bf82b704d1381e1bf826c9aeb0a9403f4d078b3e321e28a91fe9797207c3ae906488ab11547484bc79ec641aa22acfe1190e11548228d071fc2321c730845f1c723a2222acbc70ea611525e3cd751c0e341c7f08c8708be3a2478d8e9b02fa472c74e9333006e124c22e8bcb178e3b8c3fc808b054e0ab4730825f0c8e15f414284cf05da09b4135912107ea003474bc10500c911567038455267938e68e593409a0f409c7038fe1190e41148a787ff1fc2321c73086611d3a341c3a98e391d2e4cfc74d84a51e3635d47448493219538e67308d75229e1ffc3308e9d24be1fa43b090271c0e3f84643849323963a24017931f23d6021c2b78e9a9a0f453c22a8d070cc23a743b08fe1190e1bbc71c90591aea0a9c7749186a29f453c74b87dd0eaa409c70384551a0e4a6473086ef1c723f84643802108aa341c5e58bc700e610fc03a81270ba209cc242905903ca09bc10882150c6e106c1fe8255048e14b4956834aa533409c7038fe1208a321a8a7c75508aa4c6a813d0271d2e11546838fe1190e3b1c3aa87ff261e38cc74d848d2621409e22a8d072572453c73090271d3a124422a8d071fc2321c5e58bc709561664999825f1d1211bc94c861b0bce35d401791f50fd21fb43aa876700e6069c0435027a04e115495c8d06a04f4c3c74d84a50a4e121422a8d0717962f1c813514f890a11546838bcb178e453c3ff930f0cc23a6c74e8527094a409e09e873d0ba2409a92fc6611d3a3f8464384ab091a461e8e58e88a29f11548a78d0688ab11547f0846f190d115622a8fe1190e371e00f84b288ab4c2492f8dc71fc2321c5e58bc7011e02347308e07010a35d40b9849308aa168c2d493331d363a5c7448527090e00bc04387610fba10fc33085d1230e3a7222acfe1190e02146ba849324be371c0468e0702e6023c730930926561ff477187f9010e022c012802f055a3a2474e8f1b09463a6c22a852125914c267f08c87010a4c240478e611fc2321c22f8e89006e07d49a05309810a497c6e38fe1190e007c9848e0708be3a2401b8f1b03ea018c74d8d751d3a097c730812901460ab490a5309810a3f84643801f2625497e74893471d1210d46ba932f02a2381c7f08c87234e398424481591d2e))) (q (ReplayFast.packedGroup 6 0x104c59d4b7984de42fc1354b6f9dea2e62592cb2517422e625b5c48523b12da623d863696af3bd45dc8b9916ae09e45f687cb00e92d7e07c8ef5233e2c3a5acc4770c6d0c5e354831696a31af4071834a968f17448cf4b1d8c0e0bb257dc4850e0205847c34aaf81f22abc58e87b115f52c7607c8b371606052458e4b37a15e2aba594c5e116ed2c8e21f8f85267d2c76039875b0f9a0bec17c827b0dda0ed455ac5d10dc618c2557c0f91dea2c3a554c499216d106624c8e5886b70d6c20c4a9d825245ca54dc12f23090d660d48358952f127494d4a8f890e46ca546c48d23bd1eae23287aa947b148489e4955826228f2410c12f23311ec614b86f28d1b12649864111825e0442337c2f90f6119ae1478e068cd312246ba45ef893247d220dc3c508350ec61aa868c864714bc8b3431f826a41a2089c48725a903e6089828f215e0c7c07c8113051e3bd403682ff05fa2e6455a80270e6e1d4c3a386ef07622ddc02485e1201208d49508630863f044c14782c5215e03e4089838f1dea01b418f82ff06460bf455a80270e6e1d4c3a387db00ea0ec421f804904fa07ec02483b188ca2f7a07cc113051e42bc07c42059dba045207cc113051e3c2407c8ef5173208141d88bd3006e472c5238b770dde0ab43a98ee3226641f45fe43b19dea01b417f82fd005e126439b89550ea60a9c37785ee840b03e477a8b9902260a3c59b92831fb22ddc15386ef0ea63b8c774866881f3044c14790af02260a3c12f85671dea08145ab8bd3076203e22b3c093084a0bd21d8c2ff05f604ac2b3420582260a3c77a802f093225541538fd921922cdc049916316ad044e54684850cd60814089806d05fe0bf41d8866f151e09cc145807510421d4c39b8027153a2a5c2969181148e19845574a8f951a12148628a8e953318dc1fe86fb05860ccc1248a938632083a547c66f151a1214335820500da0bfc17e8a8f00ea1d6c3a9879f0e6e009c54d90dd1fe119be1d88a8d0cd60814089866f04e60a2c03a875b0f3e1f3407c827317162dac7f885d1090a0bec17c862f0dc62f6420983ae951f09e413d8b62951b19ac10281131dea01b417f82fd173209e403a87530e6e00bc0138bd301f22ad24d6c52d2301267e7c2843e92ab01b417f82fd0e761d8c77b466b850a19aa410c06d05fe0bf45548b6b004e09ec97b466b840a20844aa84850762431431985d10cd61bb45b7466b890a081408986ed16462dac5be852d230219aa4aacef500da2ad4013814916f52086142866e8de71214862466f876219bc2428205022618cc86285d10dda03e45b546ed84f6436c03a466f82263bd4334c0f917a50ec61d882048bdf41645bb43b180da0bfc17e802f0e6e1d4c9244205840a2e0c2f7802707622a822f7c06d05fe0bf439b85ef0ea644021d8c113005e0ec22f7cef51772121403682ff05fa1cdc3a986ef0c660bde2f08b68840b3bd45dc811316521214547806d05fe0bdc17e82850c6618d42e886a10bb21bd434382051542009c39d8b7b0ec6049c8ae4205822608141d8cbaf01f311b407c420580da0bfc17e802f0e6e1f6c21f845f0109044e0988ef500da0bfc17d8b7b00e6009c3a98edf1d92044c289820507622ff42428be72302291c32e8c0487633bd41928f1b1569081603987531d9201b45bd8027005e081477a8baf17a62aa45ea84850b6e0bfc17d80730ea63b7c0898513021a05c43ad87cd05f22a4c89d84bd01ce157437183b5076209e420490791715159e0b980731ece0432192c4a1086a465a102c06d05fe0bec0988b7b00e600bc01387531dbe3b24086817315322d6478d8b4a81f303e42b38669040a04f40a48b46840b3bd407c85670cd200dc01f844500e20c9417f832305fa0be40398a930eb61d5c3cf876d018a039c8bc82050bde2d1c59e809904f60b143bd8200840b01cc3aa87ff0eb61f3424982fb05f23c6c102843b09564c3c0d88b79177609ec1d6420580e61d6c3cf82fd05f208145bc8bd71775081603987590f261d4c771875b0f3e124c17e82f90b4605f404581b7054e1024168866f040a081c11a827304f60bb45c1466f96d210545be46699dea124c3348b571e3604f47638bfd0ea61d642d1817d1dc61e4c04581b7054e10241688b9905364b22334c701090a19a409e8a93097a3a448e58b3b0cd719745234669890a2c742969181148e19745af456781f2411401b803f1dea0bdc334866b151a2cdc24285bb0e0205842b38563099611fc1478fa508ae172431b466b8202054c33584850b761c0429685628cd73bd417e82f917320a3c941838316ee09bc3778277001a1d6c032879f233519a60d18ef5064a0c7c17f866b0cd20bec17c86f30cde2ee43768b988cdf12142dd866f0eef14b40aa85628de70c9418f82ff0cd619a417d82f9164a2ca4376d249029209e43ad87570f9a1db41d683b5018a104c07b86ed10421dda337c2fb05f21b8c3378b25165249240a4827925d119be2dd84850a5a05548c0855f148e12f454981490cc22e0a2f7c03f064a0c7c17f83230cde0be40398a930eae1db43ef80c501ce03dc03080670eea1ddc010883710421bcc4aa843b0bde267c30389a08de719ac33482fb06ca0c547a8838f0de625bc1e189ac965f055429684bd0b76157a549c2ff05f2302403940f99ff22e4477a8bdf086a) (q (ReplayFast.packedGroup 6 0x4eda10dc21b0b861f529e1c6e90a950bce91382f2a5e7049c97953c1887e4efe2e88638a77b4bcc31c53bb8ba22cda9dccf1b1d554ede9c88f38a76b0adc33553b38cba387a9d8c5ad193d06be0d381af1e014ebe21082f4a75b1f6c3f28ee30ea214629d5c5d12753121431c53a7846a488a99ed1550926493404380e70b324cf228cd2230a321f5a9d2c0272446124c28c8ef6a747362c32e8d8ca7430a9c11a82eca73f1d1c77c51ef893e14840c191eea72b2e846c052218bce488279cc5ef249e145c774822510ce3cec79c42f386964e54179939d87f6196257ecafd1dd22db29cdc499094a432a9cac2bb27294e6635d86b70c3d4e5e0b882a701154e5615e834aa7270ae41774f7f9efe3f428e9c15b23a54e4677486450bdd4e3e5d08c36a71b0524629538b9742382a9c4c6e3076d4e1e15c8270a64f0ae432c404d827a03bc763873d0eae17443a5876d009a4c9c59453858fba0b9a9c1c4930ffe1ff440087551dc61d2c039905b034a45529c0c415076d4dfe06d8106a6fb4df4752846119314df622f846519214dee5e68461156144fe89f906aa6f3063c82743df87be3d441ed429385260bb29bbc2b905020bb29bac7e10ede032a9b9d04518d54dc60a4830f13e94dbe009800d00c141461289050a6db12f4093884ca137426c85a536b8b4e4c429b4c14901093c060138f00a6cf1ae432a5365878a048a9b1cf9f0a1e4d863659176a50b1f743fe8801087e3b8c3a592848f531d243b087a8a6bf42ec722535da1763ada7c6cf8d0fae1d843aa87dd00e602fc21e535ba1763ad29acc30106060f6a9abcba1192545162349144a6ab052403b535380ea406c8aa5351854e4d3e8838e46a69b063c0a983831fa94d2e8bb8832964b2c940925349a08a30d29a3c5e30d4a083a9a0c1df04e14cf60b881d6908b1d543ee8844a0bf2c44589905e9eab132c7aa5335825605d485c53338a5a056c2b1532f898a3272995c59f26694c9e11a8309041d4c562378ee6a5ab05547d2516787a2075a339d167008d1896130824f08de0404339451f8c4a147c3dd504d8256413226fc4df241d43e678d8ec4a1331ffc400909921f115860b085608ce74b548128b510b7619cc33e86b726294c7e2e88f0ea6370c0c18282709dcf008477352298d96143a7d5d2291f5542c628d90b0a05f40bc0645315899a1432989c64f0c31478e98491e321594c4685a87e1261b3c2c984c51b098a04d42a252ff8fb642d297bc6bd0d7216428ccc02923314ba68fd933ea5c7203c41885d6a333466402452e18d960d2a8ccd1d7089a409c0699198a52f188c94b52d5849e11bc8128b5125931adc28752a19f6636d27eec12d01de0c3c7ee513d82ea4a827f4cfe922794ae62d28eb69fd705d47f58bb6a54304b40d9529b8fce0d3c3dd528387f61c52939c7cf076d48be3ef880124ad48861538654a3eb03bc3d551f1a16a13140a091dfa3e21f828ecc4d90d0d47160ba85210af546ce3af8686a1f300a424687ff0ffa20043ee87e70e964a2421f927f21f201228cdc21f21ed46663638f3b0b291ac635886b50af946161878200a2e7166c62d4f9980460a247cc5167816a1cda87bc5bf21ee17b241cc827107216521eac3d504253d66010846f1eb1095e0378256815302a400e515d8b5239d28a7c41714e5095612a824706953a5e2378e96a27b05d489dc12d1fcd44ce18783ac932704bc07780a31325420e0949082a20306e440b854aa1f7001406450db81b602a479050bf890e4b4a7b2c1e91ec942e620b85a5036d42de12785f90c3d09a60f28268a0f316d4243852702c6157a10bc249042d41a60548124850f0564296856484d30e0c1438268a09703bc5db8129014640327fcc4c50a891e2603785210ff61e245db4fb3851a0e0c0ab91dd24423ecc0414ff1828213148ba4fed82b23e9629681209f0b0fe421449ad890e26b237fcf090abe1bfc7d24f098ac648bc2b04ef5828606da748c5ab1cc310540db4e59826204f40a58d9e9c0f083c1e682f490b7002c42d4d759e1a01da604c51b0272151a602c47b0c692ff60a581491c012fb6702814f1c392f9e26291e097b3146c28a8c4a97af42d47f690ac97ab166c2d38ca297a7109422a4bc7891a123c6464bb985362daa5d7cdeb0cba37b25d0cbc721692e6662f85a718b12e2e62e865d18bd2df62c2858b0a152dde71285a11c412dbe2cd85a71c452d8e35d845a96bf0a6c8574b57890a412a59ec14522e92cee23b8634966f267c9874b2f891e14843dd4b2981de405c00080c49607146c28a8dd095ff151c2a58471087612aa1f0c30106060f821d7c3070606048a17bc5a30b5a3b0207cc2f704e62bfc03a875b0f9a03e417d82f9051e2c0c0a483af07592bfe17b80f9050a2bfa58bc66308a92c3e2d68454955f12142e8862e875f104c58b42f7955e03e457f8b37160609e417b80750eb61f3477a8b0f090a2ca41d7863496533bd45878aff04f22ca23e5c0770f960eb2594c2ff05f22cbc0a492e301912c9629b90fa8ddb16ec87542f796be2c942e88aaf0dda453c17b827900ea1d6c3e68b28964b42bc5578b2516ad2ca65f685e116791bb62e88b830dda17845b14b2596be2abc59d8b250ba2453c77a8b2896772d7c2e88aaf16de453c9528ef516ed0ebe13c82fb05f21b8c1da83af026e) (ReplayFast.packedGroup 6 0x186295ac485154d4ace0f98672a51b1974636528b8cba338279bc175176e148479b528586ee04928a3d1472515477624491a498ff118463f51998dc6470a003c0071efd462e8299016a2470a047ec505f870605ba7f0c52d02b64ad27cdc6a506392cbe2908175025601ac24d80730ea61fe4597863f0af523761878a6a91b323640fe88dc9eff04fc18780c49ea30c3c103479b82920c3c3cd80769e6f1e0c411857a9e6b1f7c2214f1f8ede1e72770c5a90b363372703c491091e34826e0d2c700cd34ce0988dc09a5b1f7405c4b29890a462a18bc317260218c2589cf3507b92c467bf8a8c960f13147704b05801a440a553c70126651be637c92d085ef16a417b4aa38b563aca33dc67b1e6d2a460a4813118852a1e26484ba94a7083c42d936490cb0adc96147ef82e6219494646ad877a049213ed0b50fc23c2c3b784c517ae028c98481712566031a0e2c65d08a902e621f85d10c610136026827d0172071412f86ad00ea1d4c3ab87e70fbe10fc2e890bb0fde384c237861b1d6e179c2f78e9f1e363acc2d28a528fdf42ec03a87550ffe4f1c92687ef21764e2c8e593b31c39294e1428a528d5b097c13990bb0d5a384c09e8ec70e7a1d4c2e887e70c6211bc30d8eb70bce17bc74f91cb1e363ad42de8eb30e1e16943838a868d5b42ec356813d1d8e1cf442687530eaa3b8c3f387ff249a4edc3f7c5ad27720bda356d073092642ec1398de704f6380435685d1087e1cf43ed81271cb23b8c74793971fb11ab685d8de704f63804139825f0c6218e423786210d963d44583873d03fe07ec51c41c5817209f40268485038a097c5af846f27324ea42e8843f0e7a1f7c093813d029220045a4924d0b3243aa1edc29707b509f6026827d208a42ec3568d451b021d543ff930f1b123c6c6c68d790f5316b4376c48d0d891ab676390bb1a8909f69d485d116be02e4582873c8173411402640b1861e4e02026c04d00ea1d5c3ef843f0ba202c405c93a926ad02e613e804d00ea1d5c3ef843f24560b1405c427d8162013403a87570fbe10fc2e893a9272902c602680750eaa1ffc16280b1278e49349f193cb1742322c64f8bd50cba4cec64e40b1809a02c2020c2010002010406240b1a79602c205cc69500ea4d4c3ab40b180ea1d5c3ef843f0eaa1ffc3a587530fce48ac9c78ba11621013602682c5217602e4058808502921cf43d485d12752324a058c0b9009a2d7c85d82c519261ea40988dcf024e2f8c13980f923ba2f0c319935b0ba2127c058843e817342ec026827300e20b1405c827d012a0f6c35686ed190209ec63346ed804e1ea41f68bfc8d5b121435693bd027a4e3213ed0bb04e61bb413e926f19021cf413d85d118ce18c41299009268e448a13ec0f9058a1ea424990bb04e60b1409381310292370413e8455249a19742d08e951d2640a4299818f0e83005c08f46ed8d5a12149de8639024e05245518aa70dd91ab6242849301f20b149de8639024e05242e8827d087e493405885990d5a2a4487540b9809a09cc03880b9012a1fbc13980b916be124c16293ad087e10f42e887410c722c1e09391dd1cb102e6139842501721fbe5af90bb0fde2134039873d0ea61d5477187e70ffe493464f93b70cba322c7d18c9c8fdf04c46248bc30657327432e8c9e817309cc03580270656049c99e843d017e02e48aa92370e920a9c39c81df04d50f6e12985e11c0e49e2026d0bb009a360424281c596be1fbc042404da17609cc1ed81c5160e30dc6a28d6f009a09ec6aa4b07960a4eac39e4b05827a052469f41c587b642ec0e28d6f04f6355480e93a2838b12140e28c310fdf05249de41c5890a4ef41398131029234b42968b0509161fbc0e24b05960e2c1424286390c6a17442ec85df0dea10fc3438fe10fbe02b440090310956063c2d08d7087b742ec1ed8b5f186d0f6e85d827307b62d7c6a2813d1d8e013439e87571aaa1d2c3b681ff16510f6e85d8b5f07b601cc426873d0ea61d5c3aa87e70e961ffc588cd8d27462c4c247848d16223622589c65d095616846c4919916234cec6bc43db84e6049c0988d3316262c4421281a31d1e0e0c7ec91dd178618d47cd818d03160f6c6c58d891f82093482f8d8d0b421c1c17a8369037e3c7a8abc3230d0d0cae2498321a2ae01cc11a875305da3b8c95e427d8ffe200494287dd0e960c84195843f244607ec13e5285a50a1ffa94dc4850c6230149798562a133123492b848d00d61ffc3fe88010eaa1f743a58f53213210fc21e929b0d2a12fc94b52b587064ad29f2c38302494f8e03a922b0eae1f7c21f869526a71d2c3a9806b26a6009c911835d0ce6086e0f9821a8f531cf4426874180e61d5c3a587530d2a01ac013915722aa19cc0fd93e28163009c03587e50fba1d443d49155244607bc0588740a7c703cc10d533d804e1f6c3f287df1dc61d44400933ca7c304e476453dfa0862de2529cf1b08d616f452953dd8dd2105492c4bd597aa326c2d08c9ea7b711542d685a11c054f6614286348acf097c14d8566a7af0a6c31953d58b423e0a6bac14f1aea4f429e9c5a70dd22bfa9e8c6e90f4d18f62468e9d233218f494d53cf8b5a3e0a9e6c1751a614f2e03a87570fbe4eac21f53c98922363a81fc5d1207d4f1e03a87570fbe10fc3aa87ff0ea61f9c771922b276e49329e2cee30fce))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6a08ec153023925865c689538cc62f6a316c59b190d013e4cd804e88531cf403a812723ed013e0278b17130204fc027898108220b1419c832f085225a4316809912e51eb63318661181518b64a9862d009e26042088305060609c415387d320120b1419c832f0852268c371862912d2013c16283010132265c4d9896100ee2b3c56281fd1dd21eb416d49618eb61d4c3d787cd1dc60b6c92c8afc92a718b4027898108220c141818271054e1f4c80482c506720cbc21489a312d20c0456d8b6d028601dc3ad87af05b608d404c897312a618a44d9462d809e260420882c512d210d43e98305060609c419c832f08520cec1808099058625cc4cb89a7094618b41cb848312c2153c0b749a384e61f4a238c5a91ec6131423891e093370a3c3e949958542178480f4981809e198c5b04975891a47f24b9c3030602265c4d38399136d25a6182830323cd254e4c081fd132d20b622f804c8de30c1418193868ab735b43a9404f809e1466182830307bb0a1413743a189261d4c3ab8ee30e9614621bdc46500990d6e092811d0a5a05ba19ec7550fba1d447a942c988ca2aaa0d6c6e30a8d016e242918080a716f4284404f9686014c5ce848f009e2b5c76387530eaa3b7c3ff8bb7261e2c9c22e8ee3173a2d0c19c833d06060c1c58081a102fa049428b847f0a5a2e341648b9a809f2d0c02d8a9f003e0d6c5c68053173a013c0d6859906720cf41818307160206840be802f0a2e1d847db878306f62edc8be8b27018204947f685130a8a2e6a1bdc303060e049c094811d164d0d6e1828307086a425202dc053173a06b42cc8b4308ca123c744925717361ffc3aa87831d8e2edc56b8b2700af05649b640539686014c5cd8057153e016c5c681b1891a118c01490ff1c65016e02b8b0116862a7c0d6859901de498422e9093175217dc02d40579e362e34246845f00a62e6c7b18b4280a716d40d6404f80ae2ea419c832f086206b45a183030602013c4ca899713320f9420a850109e613fc5c289531336268c02981a906b616f44b98b7d1349013e0278a9f06720cbc21881ad0b322d0c04e81b10b6a0e8453c837b054a4d621bdc07906f50e865cd8ba90d0619e41808b850e0610543748a6286f72e6c593851b024e2d0c181830102d203bc05183dd018a1b8c3b688190a8d06c604e8a9f16860ce4197833d06022e742de81b102b2041c593819d01de156a0d8cb9d16860ce419e830126da2c9c0ce81750252279a02bc04f0136013c54f8463171a2ea419c832f086206b45a18301132e10545c280530b7a4cec02d40538b6a015c0d8404f97520ce4197843116860c04029804f132e266420a8b8508be2e3478d81b106f6015e0ad936c809f014c1d08339065e10c40d6859916860c1418083070132007c027801d14ba00dc02b405b8cba2e8a027c3a1060a0c04183801f003a2c0401b804f171a016c22f89dc80b70e841828307003e007401b8b8d092600940d480871dc61ff4362405386720cbc21881ad0b322d0c180845d0de2014c02d843511d222545c681a9091a12ac3fe8ee30a2e2c02378cba906720cbc21881ad0602265c27f87311345156e0ba89d487430c0421a88eb00af117c5c6405380a6015c7cb437b973619e434284cd060213144cd41b1973a2d0c19c833d06022c9c0ce817512e506b619c832f08622d0c0d68ad70ab606c45c283a10de22e6c2d4814512d20dec4df83d90fa70c14181826e86f70c044ce830313520f9456b8b43173605144b4837b0e5a20b21bdc6cf0fa61f041bd810902cd1bc65a1855b03620e845c28303060214ec50689a9133a25d436786930e5a1bc441649758e0226fa0d8cb430ab606c41d0ca0d136106c65a18415175106b64de8b8506720cbc214855b16860c0c18081ad173616a44d4899d072226c20d6c55b06720cbc4de8429170a2d0c09f8961067a0c0c0ac81b11352269c0d6819912e906c62ad8339065e26f42148b8516860cf418083a1133a265c0d889531b8e041a1d0c39507420e44144898692c30c0c180896112be0e444b149bd8ab62d0c197833d137a058c243936d20662c9c54f81070252456a4decb43173616a42ad86790d0a133426289bc8ab72d0c2ad809914ea026a82ec2a51f2129d65808493003e2e6c2d48a75006e47f45c64a9b81462a6a53cc53302ae0eba53acb9b0cf21a147cb84cd098a24922adc55b168629d45ce85a314f2058c9b68b27025241729b6c52d075d41765ce8b4306720cf4593819d02ea27ba1f0c1630e020a941f04a79968629d45ce855b15ae1214553905d164d29d62ad852714e22b5c04e8f1b090a1c045c6855d0ac6117c9b64a718a4e058c24387010ac5156e5a1855b141b16b45d4455b970a0ce4197842916861a0c33c830306022ea420a8a6114e224241cb8395073228345268a7d00f21c0c2ad85590c522b5c2a78a7514f2120c21d848b1f054e362ef8b56a7170ccc19f842ca01b403485653818d521a1a9b2cebb0b3e3ada9adc65d19213f861408fe0950f136c5435357872206ca91ac5df24694d4e32e8d1ea6674dd421e4a87815a2a1a79acf350ead445e12982970bc249e45b59116a1671ffc40087550fba1d2c03990b325114bce0568322a5a3197467752c38cba309a95ec02908be1ffc3fe88010fba1f9c3a5843f1d3a01242e885e7046a) (ReplayFast.packedGroup 6 0x4eae1389397802e04929cac06700c600d4082538f9e3639aa797c3652601295e1f78f2e944f082c9764a2394ae288c2b68a2694af15bc2b88a56a71b4c3c745916ca70f3c648a1936d82be026a9acc23d1df113960ba84e49ecb0afc7b24e8f851e3a3a5b7c5a916dd2a3e00a8a8e8963145425851898b6e4622182c02106092a1e29a8a869f5712947d55357852e49e25a9c04f16a5424609a909081131264044508f80de423a8c6c00b23194c6e3aa86eea57f05f495f530b9f6e3fc2973c0a3026a4852935cf4300e547de0be89890c82022a775ceeb0ec94626293868ea197168422a4e999dc61f9c79c4e9382e6370a746d2b300913a1678d811a9cbb05c408f4e3589260c826e1c493004e3a3492b4d038ade046a434c6590ca60a9c2f38868962f174411a91449313127403687ba89cb2edc2d1812901de462208dc4e51a06262474c811b010a472c742845f009a2c5c72e4d7188be4f1a272c08509ca046c8d386611cb92d0e046810108de3d2a362c7ff16861ff2272ce990236007c24484e5010a35c4249811b23963a146e186c51c07068c9ed4dc3810a117c24987ff0ffa1f74865843f0ba20a4484644e589ca380a641c23d0091046e08d8d70977f17649c64bbd852218da5ddc43f1036151a190d0d90955046e71a8285023649ac04a80851a06320c71a92691776124c09381c706412eee6419269010a49ac68184931776370c9a181310eaa297c3ff8bbc9777320c934811b24d602540d1808509262eec5df810923ee49345decbbd21b23a4a8fbc0270ffa2004771874b0fae021c024804717830fc41ae821d01d63c4a5decc8324d202148fb8bc1177a49342cc9297a1d618ca935ce351906009c042849302360a7404892691c0603bc80b91ad1e021d2c6e18171100238cc9858e929c6b046c04d8e5d012e320c8fb8027010a1194148926b1c6a08f40248749270a18ca935c291010a124c8a1812702a2057c6e190911d2548f60af8fb8a46308f4911411b9906046c8fbc085090a12247498d03219b119485d411b990647dc72e811b04e6021493489891d3218cc31a85d1087e1f6c3f28ee30ea243347428029091a012411a82ef212e35c2866d061094617dc15e8fc10ca526260e2808487431d2c3ef90cd2445046e8fb8c83010a046c6818465010a01d472e8d71050a0e8208dcc8323ee39748ee800d21420214232829d0102003c4c48469094e4a44241811b04dd47de58b80849bff12342318dfea3cf194c5ad9010869f118421e843f1dfa0d3c25f84c3252e1fea8d8c41708a9460e23092eaa2fb0b948adc1512521453e22e90baa29b0ddc804514b83ca4f7a3ecc49f0fb143662d38454a147117c21e4bc385022f0a84ac00b21450f561ea8210a03f002c00880629fdb004c00680629f2f0ff41374a8b8e622a2a540c71d0e4a1c6c5404a8b8e5a2a2a7a2c2df06d644c21efc331083e0ff41ef4f359e6a01da6e3d0d90885330e2448b9a954f040424285bb25aa40c40aa8aa700163d5c0ea8065190f0fd47df4c0b830642b476e851697631694383897b246227025d1c13d1e8a3b1a5cec17d0b3614542a28815103e3b8c3ca927101152e6e0a89148971b10540dc4b7f905215da5bec5e70ebd2db6299843517612d96299818f02a2047c5b0c00b22a52d0e3c18ee30fdd2c9e9ab80c49603063c8184afd80fe00345bc47f78b821b343fb4adb82e6145a121c3110f66090a41cc6b30b7e20e2544cb3b0cb129ee56d8afd14f61c94544439384ea0e4a57ec7230e6a2a0a56dc7310e5e1c7453f4ad79a0204d46614acf8bee07d430b8b5b158b0dcc8bb4aab9dc6425a54fc42f0b5a453a25cc02123060192070c463091a3f5a057c4b901c202ba53cc023236129d6013926a88673e7c0c98433209d298e1fd83f50dc1283625e80c893d71e0c08749d582ba450a4d9c4930fad0f8628c83e093470544172496188ca267c92b4953852e094c2f0820e87c30c0c4a9900907c11eb623489b287c30f844b086630cc21a0c19c87ad181525863418339175219745d187ad894617dc99d92e687c30f843d68ba30cba2ea21f0c9eb12c2298c232848d07c2268c5d490b50b4e48f24d1c4650ac3453477e43e18052123423283e100921d243a3874b0fba3b8c3f38801251210fc36293b713a90f865318465009e08f42b08b9b097a12142dd843d141a1f941f0875d13462b5a531cb650cc62dfa2b0c04f047a2e6c24285bb141a1c042b04a0d97521a0c19c832f060210ac5c2830f141a23bc53091bf0e4a1c4c5354a0d8602168439a8b9d11d246fa4f5ca9f0cc62afa4d9c5f70c3d268e4d18074934f0574947495393aa254c4d3845f06760ce44d9863b12e526ce4f589b3171927ae33189ea93bb05549b649a79346269c2498f8313ba198433193c713d72f6c8e58c0a93bb2e742d08ba8934f268c4ee8f1b134d277633193c71e362f6a4a9c95313a926f624291be92a725a44ee89bd23961f4c98d8273054e254a4eec33b0672117c56d91cb12e527565808663163126f619d833912e526ce8e58ba2860b0c1418085e113d526a621d80c892a726a44a98493009e3ba43b087631dc61f743f587fd087a493c36284bd099e1664080846f0a1126a656b89a7a78e2e324d2d14b0ec10476181830702390106001804093030a9c98d49738586)) (q (ReplayFast.packedGroup 6 0x37fc042848d18de118434784ab1ce614946788085049639e6865811a8d1f31bc6ff8e730a4a33c4042848d08c200a45c48b850ffe1ff440087dd0fce1d2c21e843f24fe475c02385bb097a17442f384cf01ce1a3c285852b0a521b248d94525810a42cc7398085091a11845c48b850956166429287610fd239e43f2875d00e601d4093827321d6467a73cd0a3087e4edc6ae45258eaa1f749a190a31b6212f42924e73810a396c86c8e6b88c2380e8fd86ec9bff31bc6f78085091a11840148f6318fe03bc72d8cf11bfe380c125c08508c200a42da824b087a12f48c48def01de2c3c6ff424b8a4e123423080290fb61f943ef8751100235749119287094a092a6fdcb5b1f811796145900903ca18cc31a85e50bba4f7c36c8fcd0d0e14d42414869805e12644344dbb890e0a749698d69801a428267ed12126c531ee0be87d897af039c2874bad89261f6c3ef8ee30fce200428b924f0ade12aa5d5c7b50ca92ea615c826c974f082c7974b518912217e2508fc889bf13148ff432184520b0a13ec13504f9096e23292890fbe2004190424b895616643f38ee3049601b477b8087059e05c472f93910c82395c3dd8513209d092e6ae86611ae5067e2da852709ba20cc82792650072067a030c1012102096c1258061032606445a892c910bd0186840810101264bdc0ed90470842018426f885e96c3149c0aa8101031e2c0495681d70242002c00883f5204a019236fc6df16f106762c2819c965f111c647433f867e0cc41314b2783062902553d2931bd91b1624986c525f915f6246857d23a921b628b8e8b0dd91e26095878890d7168c59747899d921d4c92e46d1a23a3b74925464b8a66413a291d0890e6d0fb62dc853326f10a360b893e4821b00a46ff407b9ce60fb467e810d18f635a403d8e7908ca0a346dd8523087a12f480085990b7616d46e18dfb02fa39f2291c3ed19fa01ec73c828d1b7605640868c7b1ad2009c23284930fb61f947718751010e405c0b88dfb16c240c2146c10d18f635a40138465092601b403d8bab174e028c8d6852325120a343ed87df01d603cc77187371002492c0439239249a060411093448a47043463d84651ad246b46fd80a309260fb467e807b1cf212f48c48e7d0306492c7808761017e1e0c41a43ed821a31ec6b4802700f639e403883ed0a4636ec051813100e61d4c7718edf1d924b9473e81710a4e16dc8278e6b08c21cfc739452380e20fb403d8e790a4612f42dd8525890a400a291c07b1cf201c41f68155021a31ec6b485bb1ce6025c232843d09261f748ac43f3808e21143a4428d88ca10f4829923a821b04346b4410fa5522662086c07b1cf20a341f683f302c611545538dbb014637ec0948e7317562e9c0b981791cfa4e3c78d8e6b08322b6c3b087630eca1dac3c187dd0fd61e4c087810d087a10fc92785250a462c9c26385c301a63bc21f9caa71b7601ec73c828d07da121c6fd8e7317562e9c6b481791cfa149c9c785b51e36157c73584bd10da2b6a0bcc1730926028c09485a3176e3b243c48f37242a1e1c3c686d107e6192c3b281b502f245b407892f110d52a9e14683ed003e01ec73c8a5f82b2454a4e7c9cf017e4cb24e7c9cf01822802146c28d1b7601ec73c8e7317522eb452f845d08be39ac312c037150e16ec080852d02aa4ab42428aa721d6400c2b1818d0c4a132c37a80650d0e003488c4a5f80f639e481a8cfd051a36ec2dd8485256a400c22a84bd24391f0e2dd92b48e7f124c039857d909a1cf44098a5e851b01ec73c903519fa39cc0988d69092601cc3a987551d921ffc73e938f1e36213439e84ab102639aa03dce73051a39f439f807b1bf63fc4744881508be39ac8e58e7f1dc6123c28a91f71ad101ee1468e7d0b361cfc782857d19fa01ec22f92031cd501ee39f828d1cfa15f467e8515098a01ec8f0473f851a39f42628c7b1ce6123c2cd922f25110a361468e730e7e11949c78c7a8e7f3ef42cc87c30e7e31ea3e1cbd70f8602340808127026a07540c78dba9f7b42d43ef8801249a35a25ebcdfb17ae4eb485a87df100239cc97e8d6897af37ec63d87731ce51f0e5eb8e73271e0a34046801f0b72040484a87c31b76063c7de4bd7851a023422e85b902022f5a146c57d19f901ee046801f024e053403d828d08a93c169d98f050a2a117426291e10b3639ca782c135029a36ec7d984548e7f15a439f4bd78f863c146dd47c3a16a1f84785876f0fb63b7c262851b01462f5c8338549019205c41cc81d502ba115239fc773216a1f943a887e11e161dbc3ed8edf1dc613145d58ba71ad2488c0139155092648e404380eb06ba0fc410e873f0f6e1f0c3c581890a3604d405190670a9203241cc8a56a767117485d8cfc8afb01c485d93b318f64eb42be538f88be4e3a9d9ccfd276642ea2bece7d19fa13143168e7287db33f46fd93b918f615f41f680271ad14ee66fd8cfd277239f42be813d00e61d543ff930f1ce54ee667e8dfb027a15f478d8e6b1ce63b1c246884d0e7a297c6b48813a78a1d4a2becdfb19fa2eac5d393b91ce6117c7358f1b239639f473f8d6901d33b1c3ac8793027a168c074848f0ea61fe4771806b22da05f40168ba3011603c415886410c8e14763df87bb0afa204c28e84d4a77b132c74d53b998f64ece2328e72a75b3c6c735845f1ce5) (q (ReplayFast.packedGroup 6 0x91c7f680670ba2083407383091cb5349e8d98cbd1a4e36946ca4d27a36632f414e8d9d1a4e009c86c9239054e09ac783800d1f2143666ce91b3197a122423287610fba4f02783d0d9236632f414e84891b3a09ac13681df0c7218d42e883c91e0e0c3c6cc50d9a36632f414e84891b3a119469380271b4a36541d0876324720a9c135826d0c7218d400685d1235210fc2e387e507ea1d449d382ec9b4b0a742448fb92012416415b85c70c69368e6ce90d91b4619746d251b386f6367286cd0d9203a365286cc27b16be3662865c029264a0122859c6631b4936866d08f1b1b35428e37b86868aab0fd41df842c8a9b15542a650a1885a4bbc1fa812095270da434f8a9325d9154e2a985bca103072403c816ea0ff1a7c1b4831a8b8f0f242e350678e1e18d2783c4651e0d411e0b1928ea037124c2488cb8a02317447754ffb88c201327f7c46124fd3f2628c8b929f7b0f845f74f6d8a2a166c86b4f638e0e3cda5c9c3e117253d3e0138f4e950b2a045458a848e331c644894f5b80ea406c77d4b498826105c5a44f4f9dc648e22c5c58b080e038c389868109c53d1e1f880cf0e893cbe01387aa9e47161c8084f058cae1c42780cc75029630625c4cdf7171237d2778cf2308853bae7b684429dbb10dc23c856309993a2e3708fcc9d0b11e431a4e7f87ee0b8c2184e5b898213149ba4cc99cb2396c664812919b539e679484651a25397e36d8f0283c700840f14e5b82823d1a71ac1351981091e1288e3483c7091c0f14e578306478a71acfff1dcd0d9e1b381069bdf04d40988d1e92d725ac0fd895a9abb11e431b4d339ca6394432e8e4699e3052c832913701951b060e884308b5f1b047f785ae915b22b400e4c6f802e09c25c4c59f0b3637ca5b0c4890c5d2ce60a6808495af05240744a159892308409b8c80942711dc23d85928b9b1734234860093df0ad40f4827093db013465d41e383c608424aec4790902157a322c64512ba052c699495d8c8a2b5a42fcffb0109192e2f086208c8b05240998f4e8c4b006c13845258a4a18945098575143118962b8856f142914964f789ed0ada27c21c6c6d907190d7e1af880884b7191487b424b86ce0c6408386a9167103a60748e5b04b60212074cd5d0a4a092c72b80e90109096e6ae84930a4a096c63745258a4a02122bec1390af914963128f1b1cae117c4ae8cf10a4a37bc6ae85b90c962d8472d46258c4a14946f7885f064f0404193462584b211bc042811b1712395c6ae895d19e214946f78cfd0c4a396a67ec5150b36137a5c4c85f2552257467880850236117c6ae873f175a2664061843c961f146c41a859b20fd25766ae808512ba046c2928def206a396c2cd801f161e14946f790351cb6330c9888db0961f14946f7885f08ba117c7ad8e5692bb02144ae845f1d15257604285251bde40d472d864ba16a1f7c4008e348a4b217c3258e570496257472d852519e2121c1bc45258c96395c042845f161e257472d885f10fa04f42924b0f8c96395c237824a8c97192c5878c6e8c9735744ae8e5b010a11940778edd1e0249848d6817102fa16646d8864b02352c3e5878084970b05f42cf8eeb267125760428d5d092647f47b184c50ee6050472b845d18de00dc78d81f50236397c8db8c0290bf257442f8e5708d6217c5c48e5690bf25745c28cf1010a3574249808d1bde217c8fe8e5a971325745c28cf11aba02346f7808510be396c01b81f51cbe3c6c08d8b89180705f428a84930b521d844118c0301152e264ae8b8519e202346f7885f2616396a5c2c08512ba2e1472b8b0f806e46745874b85810a217c72d8b8388be42ea567c1412369257604b808518de257472f885f1cb6124412dc4c504b525761258e57094631bc232885f1cb633f45c48b8512ba046c99f87ff0fba10fc2e885f7159e186a4aec24b1cae12248c08cfd094617dc84e85870ca5217e0428e7f19e22e0c0468d5d10be3a2c22f895c90bf2e0c6ae811b10be02125c1c0851cfe33c46378e851bde35742dd8e79231240045c1811a9cf33a146f785bb18de39fc6788d5d02be092c72b808508ca3b7425e92890fbe4cf440081bd24ae213c73c4e858346026a73fce7f00e2025a73fc0851de2395c74285bb1cfd3bc60428f1b0236217c6ae4edd892212342478e5f1cae046c21a89bc9d0b01c404c495d90be25747424e8b9e36395a67ec4690496395a5c3c4dd106633f4827495d805e37bc9c6811b08de2574587c1c51cbd25762da89bd161e246242fc0e91cae117c017938d1bde16ec81a8e7f19e103a6222885f18de3c6c8e5895d0c4a03a408d485f890a2e1c42f811a970f009c232938d1bde16ec5c384bd25121f7c40090cb24992e1e2328027271a37bc2429003170736c40c190cb1b8503a66f78e5f170e2e0c0748cf1003e05e452f8db082f3124c79b870702f1189678d811b08d22e245c2862492bb3c6c08d846917122e142d18def0c4b40d4678862512ba36c25b0cf1b1cae2e245c2873f026236c42378b609d0b3a1472b4e7f97122e1422f90bb1cb6121473f8127026236c42968563108a1bec37a87ff08aa3f3437685a10cba046c77f8e5e9cff117c39f8d5c99fb064c67e4e7d80da3b8c3dd80870a26481a739c2a3042137fe876916c8d1f127495f452580e61d543ff81c5261e046c4de8e5e8497) (ReplayFast.packedGroup 6 0xf5488a43f3886a3a94014848108f2039c28083f326b94d1686a934388de21f286ac00f002a4352843d08708a94cf66278c9f265b04cc84350ab84f242ac03a439d915623e41ce8910860f00140018edf1dc60c1a159c02908c242d43ed87e51dc61f9c3a88ee90a2e17bc024804707e2033c10f80f305653dce19a8f72a0c73b8c8315325998e04d4689405b8a5a016a98bc1711d1d4b4e1c1828f272e09ba8edc383051e476a7eac18f1fa94b262d393c2a57f121437a8f5ca51f16ec2ae4495892a00bc0be8087250f45ec7f3527d828e4f42591c46516450c1e0b992e4815b0c1c05692a28317062c8344e358a2a38d22e3c5150b3a49f21ffc5c7027e0ffa93dc51524f949a628a91e5898a49ec2604bcb979615228dbd1e5098138d62ce90d69b3f3d541914c6f88aa09e403d422398de048a110c22304421cea680cf7725dd335670c81511a312ff68db8e3519ed1ece2ac90bc8b8f2ff41ff814d19b50ffe1ff813d028234021ffcbfd19a902a601980a886230fdc16f843084831a4c0fc83110f66090212dc22504b50b1e16f8d9e822f045c1ff85c68417082c9544241858e0902932c1c7037a149226bc6b5065a204426b52378b3a166c6ea48b3818602fc44a48a7914e22a40fe88b2a45f02f445a4ef3839a3bca1d8c855076148761b183cb08553e167bb8f84a41b1454249806d0b52300c8fc86410c7e022c414857aa2df0f9c10e835722dd481e28885090d924762901c5ab278547f67c592229ecb3d9474b51f786a61ee2808c6bd25912f161508b6a82632f148db813123d22a42098d1b7027a04c407e8149024e47dc793cb2b027a04c482280fc9b7b197403d4b2ba36e04f409880fd0292049c1f08b2b01d246cc22e845f0b7647f46d94b2d897a4042595cb2d16560f84242810108de16ec8758f271b7a472c3308dc49e4f117c8f08f272455478625e89cf222a1442596c3e1090a1c0423785bb2366158c22f847f090247f459691e0a3fb1214380856308fe114c2e751b78262052c6e78db1029604c409e80fd178a41146244bc5a36e2f1409e813101fa052409391f7810a16ec59a8b31090a1bfe38086f90ac610e423f91e08df33c2437f84c90df147a614790ae88a71af435d8452a3c30a3c7c790ef16d546de0a58bc50262373a5e2c37b178a04c40a58db19b6e198c6eb4bc5826205248db846506f636c43318bc4a36f11948d94b878b76149c5c345cf890a1c048758f090ac617d423f85cf0026115a8d9c4851fd945ae05f82cb246d455e19a8331034143be23f8bbe9abb352432e8d4a95ef42cc1528e848e3342cc1528d5c87371c6423c8af915ee0e6c86cd0b30c690e6e1cd871908f210e400d843715f22bdc31985df20861a1a38cc719050a34f238ccd4b0cc6350a1d5c5e10c5d0e6e1cd83ab0e320a2c69d4719861e34fa1d5c39b1a7e352c8778d3d082610bc86c88e905164bb41d4c729121d0e6e69f8d4b21de34f4209842f21b21ba46a288db08360eac1d4839b195222ac47488f902b2445476a8719121d43be23c93d8a1b3352c86c8285003640a46a1865d1a9143666a58d3f1a7a10bc2098910a1671bdc37e8fcca14b11942c390de848f08f412350878146146c26290b50fb61f8476f876f1e1647a25ddc6350c661b8c2e88bbaa10b121c0414fed8e0242bc3178273263d1936112864d10cd3a3e0a98e8e9f2b1f843ef8f0b10023e542a14a8f833e41f42508a8e9e7f1f943a887db1dc64e92783c4c50a8a20643ef90dd098139667db916b0a8d38e614e8f909c0314544c444338866143a030c5b900c1282e2cd85151415378625292eb0fb5369601b846d00c918f623190ee8b0f009c2498465262d14e6232933f0fce18f225bc4b70b0e14e26d1d3df0c69368624484829b3f0dac1148262840b060c925852104093676909924a9b37492c0c18521210927ae4f587609b33117c3ed87df250e365e40085990dd932f60179090967f429418f441b84f209dc139841b0bc237842e89041215e379a20dc2730c6209cc13b8279233e106c6f38cbd0fa61b8c37b86fd1bda2cfc7ec8d9701f92cfe20d827704e609e48cf8cbd1bce37b43e986f7167e1bf4371814b1b2e03f41c1826f002e07ac5928171054e01cc3a98ee31a76022c2498de49b2f052c59f851b23aa435c3a987590b3a3b7c7858de9063e15241bb84bd04de005c0f59156883709cc13b8279233e32f403881e520124a9472c8167083608540108631077e01c4162809d1b2b0b5c4b1441b84e609dc13c919f197a4a94804841b0c6132f66f08cbd0c61349e3528318997b07947008cbd042a00846299269217532f68048c3f8db23cfa3fbc6910fed0e86232802707421d8c91c4b21a012416424491430bc20ff42e38636963f421c91145ff807617fc22b49d9854e473a13fc66121ee3a7207ec0fd1b390946975920c81fb03f48598d96849717441488632848f009c9118f8b12f103f61238cbd049627646cf80fd1b2a1214142863916be177c6cc8165063a4dc2125c247197a27646d18d9e848f349c8d38c3e81fb349c61f824704a200845908b1f1b42366c01b846b22f203f43c0827f03ca3f0c057824b224238e474b4da19b3a091c4168cbc93b3349c61f8d9d217633f422f8da0848f349c61f808f1e22121c6cf89d9024e0a54128802108de)))) (q (q (ReplayFast.packedGroup 6 0x55c38c8eb71baa174485881731b0d0e5e47c88ab073a0e5c5d388e887ab1aac18e4361a322241207dc0fb00f60a748d3843526fa0d841f98d7f187a00a48c583d487e703ec03d91a7053a0d8421a937d09260fcc64883d50fb61f943ef8ee30ea2200482d91550356495a1f9c0fb00f6469c14e836107aa10d49be802f271a120423e87db0fca1f7c6cc8ee30ea2200465185170dda06ac81343d581f601ec8d3829d086a4df41cac47921bd0d8621a937d01a211e41cd90df01a210d4708848108fa2eb46cc8e22869f0e541cc88e08497034421a845f1c2103ee148866101f60344027824a84c34bac3fe424b88f2006c21b86330c6a410c7af41bf9ebe1bd431a40fb88fa1aba068c479086a03ec06881bf00f60d3c1308361011a2c6458d8c3d25262bdc6ad8455047a09d4125820286c3034407d8435069e098465d434fa6fa023468c845f1a2109860df80d101f611e423e843504c20d3c1b08af115ea344404b8d250b6610fc21e85d1097a4bac434862f0ffa1b543768fcd0b321a6483d4361869e06fc03d80d108f20d841e085ae86c30d8407d808d069e09840df807b08f232941e0c29121490d8623c847d25d61f6c982434f84c206fc03d80d101f611f421a8ea51a323af40468c99069e392c11e90ca869f03ec0688d19011a326421a8ea5259e1d843b187dd0e9610fc91185d1046a03447cc8d1884c301b40df807b01f611e421a849f04c200fc12390e1012e1d843b187670fba1d2c3f5866117f23a945fa8e4b069e48f475b42d38036003c2f08e7284c306fc03d80d101f6198464c808d1a3106fe06880fb08f210d404880931a324df465d85b32781034607d843501a2024c9be804c81a30fcc038806b01f6120423c801b001e005423e8019012e034424c802f04c20b4c0df8127039206ec03991610eb61d4c3ab879f1dc61db477482a71f6a09ac1e3827308aa0d848188eb71742131489f845d00ca08d412c8e4b061e3da41c0c00504010d86240847d1baa3b540c185931d7506fe169826107e603440178499090211e400d847d003206fc03991610ea605c4771811f1dd2375415381831f6a09ac75d85b90b264b6c0eb41bf85a62fdc5fd80fb090211e421c801902920214098814b023e3adc0df86f885a7098407d83f301a20c6c03d835900e2025c22f812700f6120400c8b2b0292030c05f812308aa225444c83b90782017444b889305a622421acc45f087a48ac3ed82cb242d0c6e22f873e84c301c491f80fa81a301c407d80970202034403880fb07aa025a068c43500e203ec04b803f00f6003c00a8e4304ee1bbc3ad87570f3e1db4422845d0202019411a826101a207240dd81c706c20c6c1c085110c220d6421d8209018222721acc89b11da22fc482830f06b10e0607d81bb024e10d421b8019097a13340b0903108aa48946e6436188f21b2428886a70d4618ba068c43500e20fcc07d8097001e211422e80151d4a0404032849317ba2f6c01f81a3090200643458fcd0d121b2406881491e4e11541c092ad2049034644788b506c21b0c42e874301ee033c06891608d1710d403880fb012e3a94007884508ba0054080806504c210dc33a831b13da223c45480c1115e1a2c26649ed88f211f40a48f27070e1152422c43500f6390c13b8bdd17b610e423e8f0f0ba243d45d08eaa87e710d46bf884500f60fcc21c847d1b0e2c6458d8d5b08be09dc78785d121ea2e846c6484580e203ec21a884487e701c407d843507e62116049937d13d90fce03880fb20e6025a1eac0151eb103ee1ea83f301f601ec007804d23ba32ec42285b30879211607d807b1f920fcc026800f23ba12f426288451a3d215623c829b21b1211657a848108f210e423e90f50bbe406494745b3886a3444240847d175a366469143d581f601ec21a83d51a3216cc026468b89024afa2e5c45517f611e423e827b0bca392a2d9d04526f90f5607d807b08f2003c8d240fb834611e40078015086a0f5407d8d191f5a01f475b8cd502ba375422a932d26fa0404237920081f70f5407d85b3184e0fcc9a145b387e603ec23c800f1f5a01f40a8815d08aa4d0c99e45af88f210d46888c91206a2e6c8a48eab1b9a0574996845481f70fcc1ea8479001e10d407d8d111f5a01f4755812702a205748438dcc81f70f8433083f307aa003c23e80fb03da16bc2d98fad15ea172c69245b39e32347a2d7c029086e14ec26290b510fe1f6c3f284cd0fce1d4434486a71d3a01248cd888481f70f841f983d508f2003c07d8cef17023eb403e8af71c9e054422a932d1b5d03ee1f08661091a21f401f82c5034608f477e88750e921d1c3a586130c2a183419f87dd0fce20044428889110e10f485a91d70dda175434585af097a133c2cc88550ada142c41b888d01f6040c43386b904320d2a1f9c43521aa4df21eac435268a4df42d98845268a0f541f9888508f210d485d8eab0c7a18cc13980751eb648ac3a988598472131c3f3827e908b0f542d9843908fa19841f090f50d5f489c60745b390fa1744309887505aa3c3a1f9c2c508f210e423e8ac3157e42ec64f8fed21ea31bc98f43d5a68a10d47528c9926fa43c4725887d07e621bc21a8ea50346120423c801b001e005400c80f321763adc2dd884525be1d242d98efb105608d442c86af111213e4307855f0426) (q (ReplayFast.packedGroup 6 0x107e5d392dd245d0fe6174826a85bb1ca44a641cf85ba13d4072836f0d6e01f41ab81cf0bca10b419c83fb1f9a1a6c27f8932872b236446888cd03fe232a0e7c2dd09ea03941ab81cf072a24ac47b85030182228a0e7c0e506de1adc03e81cf1e790f3e442887d087621fa16ec0d100fa03941b783571cba3cf435b83fb03a310b40e7c2c51f9221520e5c89b124907060c180fc81cb289c12280d10e56242427a84ed0a0613fc4828907112e240c21d84ad01a6242c308860313da233c48684d506ba087c407883d0f4a17c432f930280fb0914068807d1e2e091403e894300fa09144a084f5039e22ac48280bf112d01f64a0848108f20b7427a81cb03a6159403e81c101ca1a0c2dc8f1c83830d5c44640e5884a107c0e5801909ea07440e0836f0d6e005427680e506960ef490e907f0492298a1dec3bd112a22a405f88ec877b22cc45780c1111d01f60e58019001e11e40e9807d0902070408f85990c8a21c216ec94106ae120421b847d086a0b741a0833907f60fe41fa87a1083e24f448088c90b261a7c27188f712620e6468142dd85ba25041b7842b00360f3c13783bd00362bc406889410d3a18921e7c2dd12820dbc21583cf243a1a7406886258e563e6445842dd9ce603441ab8e5d084225041b782dd0e221c5431289ef0cf51896240847d0322415216ecbdb05ba1894739c0d106ae397400d912917653976395893c928f11946454943839221ea4a0c9410e520342438c9430396074c43849438036003c00a80191162071c96f43b987ea0d8c1dc842a9283091448789410b67172c068435781a20d5c2d9494183a6222249cc0bf116d245645b8929017e22823d0c48106860fd474546e183a610c22d9c71d0e36252a1abc70501a20d5c2d984f50dc20e543d08e5d11e90e5618083948f431c6c06846e18e3624a22d9c71b0e4624e21cdc91909ea24521cac6b709021a7c7e686e1077244521abc2451e4e0342122c0d1048a1c142d942fb925210ec4a0424581a210241ca8e73129e034421c84371286184434d860311aa3cc44a38ecb06ae0b6410f88ff0d6613b428182fb07ca24bc45080d30e8a1e8412284ff0735250e73980d112823b2c27f8921087613d449449339246250c21d892a913710ec499429f88f2049c14f847d222a1adc180869f1f9a0e1c098907f002a10d428184ff1eb24c9444d80bf122a1194794489b886a226c44c84c51cf13e6647780c3124922ce45988ed017a226a799c8e9017a225a489c72712253c9e38d89109e2f1cac4844f05818624a2765c72d1d950a7e83f829f22291c8639090149dbb120400c81231736047a0e7c1cf10f51cce39880d08e4f1cd4392893c851b1cd414647218e4e24f439089368e4f1ccc393894c9d971cd449c49138e46244a739c72d01a1397628180c11141335639a80d08d3b120434e8edc9127006c4494bf588fa0fdc9ce4bdb803640a25d3c8e10e52237a5cdc5850f692c6e73f826a9633006c147826e95e30ee41374abf8d461332531c01b001e431a513c39501a1236646c81f903f623c24f6c91101a20e54301872b121a242422384ed120d0e6e1cd892091f3003c00a8f3291cf006c00785e104252116513884491cb18a42ef8439003610dc46dcf3104dd234e2038f2a917f1cc445a489d8856224e1df885d87a209ba422c4790c2218ca3a1c74311a91d9e00d913108560fd413847438e52234a39fc3331e2d1c661148f048d871ae436a8fcc80bf141402f468b91ca1ca4473468988c601d43aa80888bcb12041b78a630859172e2e589370e5224e22e5c72b0e5e252a1eec01b07b90ea61d487250e6225322d9c7250e5a253a1d4c9130e3a243a1cdc04311410e561ca83a912210e56398872d12950a36398893684972224394888a81f705f48b040d1886a03ec1258d1101a2384423e847917b610e45ee828d21e63aac7e887550ffe1d6478590b308aa050c3718ea50b522bfc820428d87363a12125c0fb04960a3465d845f0b660e6c1ca424b8d12179422a80fb01a233840a480fb01a23384146824b073611e42e545e581a20e6c2f2868b215e387a345c28d01f603442f28ce1049642ea2f2c0d101f61a2434585e51a3d1abe23c90d88d170e6c8574689851a0e6c23c845f027a172e86e873c851b03ec68c839b0036361c146807520c61d4a146c0fb1a32034470c8d8722c637540178499090200642e5813d051a45822e5cbf701f6172c68c431186d60c422f2cce112ea34622d7d30922e206ac856439b851e0e6a200cee30fce4e421f9c02f1bfd0e76443864311190e6e1ce827307360fcc142807a873703ec068843519c2384412593c707350e7607d8d1901a238641f9807b009a034470c83f300f6006413980fb1a3211540a180770ea63b8c21a8ea51b0e145c0b8848122c63754092802f22da3aec1ce8bf717f6003c00a847d08ba4df412f806500c63b2c2da859308023d948a843f388aa03ec06882c5082210bc04c887a873b09cc07d8d1908aa034470c814300ee1d4c7718d8701f6346421a8ea501a23864240801922c6145c72e8dd481f703ec1f9829d073a2fdc5fd84790872006c23e86330c6a1a8480c90430e050fce14880fb17f611f423c839d08aa01ec0688e19082210bc46d82751c962fdc2f2439d88f2003c04180fb17ee2fec0688e1925ae) (ReplayFast.packedGroup 6 0x1b0c351438782160d84392893283a307440688481001e3f241dd83e116a60ebc5988417115604b4095808520ba2b820e8c0d1034a074434c83cb0d860e1c351850309ea22cc1e7c8ab0e4a22e21c3c6b70d3210e421b86870db242cc1ee842e83a3069435b8357048a0fec1b781d10c490c0623c847d19920e1c1ff42d386021adc02f847921664bb442282d3266202721e5c1a5079644540d286b706021aba1e5c1a50d6e0c0488a90b307960912175c15720b906960d2805f01a20d5c1d482df03a60eec1e782eb06d61b84217834321650f3e0d280d107520b7c02f81d30776034416f805f0752074c1ab847d086a4e64859842f05c619649c582dc87770cbc19c83ce86ab0ab489c431181a20b7e43e82df12990c0e181893d107a2322181c303118615b446043038ae215d449641a586aa0c440d2862100be091418183fb05d61b82164c2c926f50d560d285b2860709141b58620834b10dc1aa887301a20c0c188873103490d561818409069f0a3406843038d721b541cd831102160d3c18188f1087623b443b835501a10e6e21c84370ecd0d5639788ee869f0c4423c81a5121e0e741fd832f1f920b1421583d10c650c0e36a831102160c0c1ce836107f6034439781cb239a017c0e983090a1a496c360838f07a20bac1ca866e86070d547e482c50cf20ce41978303003603441dd885d08550c461cd8733069e0e6c188811d0d721b5442a86a111d20d5406883bb86721b5421b828d0e263b5c2c185691176241c06b8809120a1544266434f862204747e482c506720cbc215834f01a10e6e188811d1f920b1419c832f01a20e6c487842b069f0e3c1a7439b85ae18a446f434f9f92198c1818b1901090c461cd85b30622091202cc05925950c4602f83fb03a601f44a58355077623fc1fc92531f7e23841a7831087f311e40ce8634877701f421c84370dba3cc43da8b9b239a1a9c2b488c7125e3ec4494419d80fa017c0e983fb05d24b741dd8ef31ee622dc76e88ff114203940ce88c6873701f447a824506c60fec02f80d10b96074c21683cb1d090c4642b88d4823b1a84361410b8216240c1888cd51231042e188891900be006c007801500321e940fc83f907f603441cd8303065e3f2447d84310856198c0de81c7023a2cc445e810b11590fe6491831110ea24620fcc1f900bd0f8e17183f887371b0c06886990e5e247a0fcc2e303f2017a188c311123e0e6c491871d01a10e6e2aa8311123e017c068873112060bac0e9836b1e790c462cc8311124601f41cd89210a0621e2188c5550c162474359837300be01f449085031132034430884ed0e4a246c48b890301a60bac0e98311079a10c447188eb07c6089432682f923ed15562aa87a580fa24822aac7a5123e166402f801b0a0603441cd887912461c9448181d306de39fc2aa827090f3226434c86c30602030447547a58d7e188402f80d100fa1cc438e89211206248c35081d307f61b0c19783cf9f920b1421841a5924e247c21d893e80bf03441e7805f034a21ec43c8731111213d4281888b10fd06960d283010d4a1b0c068805f10f61c94446476786021a9434343eb8daa449a1e7c3cf01a10f961f583e512011c7e08b826e851b0a34484872f121d0f3e1e788828d471e943938908879f017c39a887a80bf221c0d2805f10fe1a8c1e7800f0036005400c88810aa24b7c38f83310ecd1c7e44381a500be21fc35183cf01a210ac197836f0d86222438f888c910f224c0d24881886e133243ec7230e3a24da1e7c3cf10fa03443918882879f0b147e481a5079e1a8c361888c90fb017c43f81a510ef10dc439c551157d21be1e98479087211f41a190f302dd0f3e02f887e873b1a8c361435f88c23252194c3291e5a1b1a16fc71d0e5e24f202fc2df034a10e400d800f086e005400c80d100be1ae436a83fb06be4b7c1ce872f0d0e1a64444435f834a017c76b887323a2220406b83fb1f8215a436a86b905be10e421b839d0d0e1a641af8888873b06941978fc9058a0b5421583d110ed017e06882df046a12f423e8435111a21d4441871d1112140c02f84ff09da21bc1e7887d1102010c3018653110e0e74597488b818221ba43ac72301a10b7e25e81a510ea0b7c28f888d01a21c7444486150c220f3a16fc875097a2fd416f836b034a006c44e42df88fa0b7c32b86070c1a0f3a442c46108be31ca42ac439086e0c049c0484f87fa4022114c229067e0b0a122c24500fa24421abc07d06ae253a02fc00f002a017c031483d8ade24c23d2c59912250c1e09583068f430a945b5479b85122c82360c36d0d811a2e35c8e5e8cf71c94545462586de3cf22e6c22d0b9917fe2da884e8bcb128c2ff451f87f63caa03ec6e300f911c600684b2883f117c84c434d84f61e6a16ed3992041092e0a084708487126c28f424182523faa0e7c1471d210696445807d81a21ca403e40e5834a042c07e407d81a2073c03e868b0482073c444807d01ca07e600d83f880fb073c072807d05c6222203ec1cf01ca03441ab82dd07f61ae403e842f08620cbc0fc803f04962bdc04e41f9839e0394068835705ba0fec03e843106c623cc349843508723b444a2836b0e86087c1b6889f069a10bc1c7824303f2107a120c1cf01ca03441ab82dd07f601f4218836311e60db444f836b0e860d34217838f0482))) (q (ReplayFast.packedGroup 6 0x1f744008663095618ec21f843d1d32352a19dcdf50673198c70f432fa5260c466ef86631bd90c0e2e88301887e0bfe20087da85f70bec17ec6611b790bee6fc86631c490be6108864b0b9a1862174c2e919ae0dec16f42e9801e0b2416f863b058a0ba46f18b4d1696122414e86330ba235047978493004e119421f8b1f0fb61f7c11b823f1dc620040438ef7249a3d1c42386670b4e168470589bd1c190b261648e0e85d30b7c2329293009a335a16fcdf105a7198c70842c98cba384214fc09512b50a3610b9254848b197c68b423185fa0bfc39b422d87ae4c0210cc183093a04e48b04213883601d2101c51b109507e618790fb1ea1074e4428e6308ca31c20e8c56902fa2ec20e5c52d266d07260078bb31dfe1ed20e1c00f176626f43da41a58d2e404a0cec00f045a08c400e412b88c64d62068c0d102563de2068cf8901f902f67d980fc802b05f4906400f801e005412240838b3621b203ec48d0dda2144226405f891a4af4255405d8922124c6b9401b805e3fda00ac07d002a003c00d894b09f2003c0e8401b8d7e020c00a84f509e6069200ac00f00be00541fd801b03f202f40e9805d0dc210bc068807d11c20d8c1b58743071e252c42b88f481cb08f410140bd8036020e00785b280370054007805f00360f8c03e892907f6017c3128ef3038e24e4450405d833a10ba00ccfb3033500561ab800f80ba039400786a301a1003e00783d300be071c0fc842e801f0064072805d002a017c2408479001e034416f86a30d6e1a6405e83bb1f9a13e4041855f060222e439188b08033006423c800f2281006600c80e512ba039402e801509f20c4200cc0e500ba005402f80d100320734282872080330344072805d002a120400d800f08fa00640e18593023e075c16f86150c12183c277865306060f341098d33114e0e541e886448387034410c805e81cb039400a83cd00ba034427f83a881cb005402e805f090211f407281c90aae13ac08e85bd0b2e006c38f411d8aae0f6484040e5802a140427983bc817b0f44929405d88f201741628fc9023a18e202ec01500be11e405e860d00ba184c30a863303860a7c35c80d10daa10e423e847921e642cc0e582c906620dac3888fc1051a195c2c28edd0b72099416982e905f2227c47e80e511890be63318731072e03a2174c8b50e6222aa169c0851e8222fc1cb42c9851611f4131833f0e31070e1398235086a0cbc19d83e1179a2ac413182a31eb62b8205ec015038611bc00a84fb073a0f8421a8bcd0d721b541cd88e702163f2402f8ab111ca43c411e839515c223344488079017a229a0e1c0150386141414fc50100be034414683fb1de5070e21c801b086e070c2ef862911b5070e0e186b90daa0e6c23c843908fa0e5416483e121e60a7a164c6b90daa0e6c0e1843908fa0b2487a8701065e0ce47e480d1010a10ac187841311d10b2635c86d507360e5414fc1cb1166229a0e5c05f07b201e4840816f038e0fac1a741c38d721b541cd88e7002a1174371805f08f210e423e810b216643cc06881c31c8a38a404284c5029a104c4578f711209070e0e186631c55070e26290b50b4e3e5208bd35f19cd042e1f08b70802b072c0d280150592140c21a810b0386069408b805f03a616ec9be83cf09ea0a7c45942c9834a10d4085801503864df408b805f05920d7c3518727039a06f418184e7079a22cc02f88a510e215c445c42c980be120423e8593043306f43514015822e0694007801505920194308821901a2069402f84f503a60e1a10cc1a5001e0054164806508fa182c329805f022e024c34c86b704323f3436c801b049e0344351925f04e10b2608081168433045c0d2810b086a3f241648101058a0cec19c800f002a11f4032860b0ca625ca0e5c1c3034a074434c81170d6e042c21a86d50d860e6c19c8fc905923f04162810111f216e430587d303960f447be41cb81a210d40eb858b039624b449a83e1088e2f320e5c7351e6622aa0e1c1a503a21a6408b810b00be003c00a8435038e070c0e480d10396184403286a305921b0a0e5c11700be07240dd81c703a203440d286990216120423e86a30d860ce47e0858f09ce072a0e8c2450902045c02f81c708f2074c2b181cd034a10dc03e81d10d3e133403e891483a322dc0d288f50d3a3c1208bc1a508f2045c1748634822f07440d2805f00360d8408b836f1635045e0e8836108f218cc0e8836105f603440d2810b001e0054308860300ca086416986a309ea045a169c6990fa61b0a08bc6cb01a21a8c276811684331adc3e990b2822f120423e80d10d46155c2de8597022e15a434c86b70e061a0c1698169032a065c1a5821905f2225c48280c111d10be61f28725129223dc451893111ae0be41a880d3088e135a1b0c1a500be0f6492983750c520d821bac3d901a213d43d986d50d450d8602f83d924a6069434c80d102160d841ba86c3070d0dd65a48fc885f701f406881d1034a042c1ba84fd075e0bec28184f105d218a41e581cb83961cd41b042e980be0d5c12282e90c490bee0d2810b0d321a6c17d43af834a11e41d786990d3618da1d7c3af034a0dd40e8810b08f2140c278863507970eec240847d086a0f4c361842d25de10bc2c6886f0606469c1afc35f08be1194646435f86be3a821d7c1a501a2091434c85030fa6) (q (ReplayFast.packedGroup 6 0x1d43ab87df087e204c21841c985fe072424382bb05a6288462a42d3890e288461582d317150c0e9098eee83930bfc24381c906f2003c17f8487057630ac62a8c5108be198462e89bd18b62eb498242ff85fe007c0e484b285ff0aec62a8c2b18b20bfc62e845f0729072618182bb0392023c62a8c2b08f20b4e22f8487053a18cc16982e688f3072404782bb17150c0e24481c9011e0aec62c8c551856117c23c830318b911e622f8c2b072b42d4169c45f1bc22eb462d41c98136007c0e492d705a634f46f881c90136007c22f802f00da121c14890bf01fa028c31a863327be17440ef8f7485a70e541694473863a4bb496384cb0a210e560e483950862003c22f89bd090e0a4433186330736388a218c6631a950ce63ef8d968393026c0e483391be237d400f905d02ae01ec21880fc8873117c98842ff898a117c17f843c8673072404d801f20ba055c07e82a5072a0ce4169843908be123423984ab16de378485a44738ffe1ff43c18ee31dd20a9c18f844786ee09b221ccd4b0863117c9b543cf898a3edc3ee85490fe213020e4c1c9079e003c2448df51a7a37c422f84311dfe37dc5d690b4886337c422f8df51a7a0f446fc41c9879e026c1ca800f09123bfc00f84310392382c70685150b360a448a981271e0d10de8c980c88393117c00784891dfe10dc14886330ba207243ed84c0839312241488ee30fce3ba42f782a70bce09b40e48654886f386c22f8bad086b117c98344319a8235146a3845f25d110ae76487fc881714bc7af43f988be15fc21f82cf1ed50f3e04d801f02d2454a1a2c403068a0b0a1cbc6df04dd0e1e8549070867b0b341d6432f9bf6194a196c0290ffa08c43fe83d70fce1acc74e42f58d764d9a174c7e9067a1fb215dc32f05d2118c026832d07f232a4007832d05760e1c174802908c633841cb806d0b420f9492642f39dc2336a15dc32f065a0e1c174846307f218ec15d8273079e0bcc17a840b009a3b82205c04d19b50bd624684631f0649345658ac907ae336a179c48d08c6129497587530ffa01d42558cdb0b4e338215dc463007e02541e78f3f05ce00a42468463009e4a7c318908d25d621a43a387fd009212ac11a859905de0bd415d82bd0c9e4c4c30d83eb1f8213bc1b783d30b1e0bcc0ca8cc912d50fe61968387065e0ba4231803f012a0f3c1fc83fb850a118c79f82e70052118c31884010e8e012411a82ef05ea0a9c28f92390ec61fac74e8643132207ec4e143f9809a337a1e7c04d19510cb619683ce87cb1ffc3fe88010fba1d2c21f8e8d08790f2e0998d9a865b003c197829d090e0ba42468463065a18d431989bd0dea17441f284ab07f2118c21f8b1f0fb608d41d792eb0ca20f2a1fccd470b42352a1f2c29d0c661744231899e865b0cbc243838705d212342318d5d065a12ac181800f0b320a74014848d08c6013c5ae919f0ba243bc875843f163e049c0ac87db175a08d407e8ee31dbe1f9c71084731dd2475c6cc8171054e133c59d85910a3e0bb2196c06d0052123423187ff0ffa20043ee8ee30fce08c43a58ee90a2e3a748eb8049044a0fc406b86b3047e0cb43df8811107e0f9432487bb095e15cc26943e58b2a10fa1f1c56f23ad0f5e0368029091a118c3ff87fd10023b8c3f3874b1dd2145c74e91d7009208941f880d7047e1edc3df878b107e17b42e287bd23f2146c0c443cf85d20cbc1c383cf0c760b14231829d091218cc2e883d707bb00a42468463087e1eac3ed87e50fbe1f9c3a888011d3a475c853804887af0a7424486330ba210fc6a28de1175a386a1e7c2e9065e0f3c19782e9091a118c24486390ba2267c25585a71c4a0c046a543d185fe42d21e7c4631c3a12246a28303860618e21e5cf1d05d90ef624493be87770fec7e043af80523b8c3f3923924423a721cec7fd1dc648e411288010e9601240238ecf06ba3c521c3c39d070e0cbc01f83a9812a0f6a1cec387065e0ba4231804d19a10e1e19782e9070e4a4c2318baf001e122414e89bd0c6637a469d839b8ba22eb421f438789120cbc17483751bce1234162802908c618e42e887ab087e1f6c3f287df1dc61f9c3a888011d3a475c024933f24ae034c10f85a721164e4469d437589124cc2197c38705d20cbc1ba839b08c6334c2428fed01d209ec6b88d3c873701ec0078dbd1bf226f46fb8b45168207b42428029091a118c2d0925700fa043402f87ff0ffa20042f387dd0fce1d2c21f91d700921b2c2e881fd01a608d411b823f0b2a18cc5b087a10c3620fc11680e9085e13fc3df840b14c10e5e4de8cdc870f0dd4174812b0e8e1f9c3a588011dc61d243ee848d08c619842558663087e10f479c8d4a86eb0cbc1748375070e334c6ef85e1168a2d04242863304e61a2469e4387a526377a1bac2e9065e0e1c1ba84850bc2198c319827319c235c46a543958cc6198471243758052118c1ba8cd0870f198c55343618cc63382197c2e9065e0d841c38cd3168a2d0419f841e870f0cbc33183870ea60e521c3c66305d200a42318ee3072e1d241c38048872f1d541cac21319c10e1e33182cf2472352a1b0c02908c6336c6fa821308363c3c31e836086eb084c20d8f0f06c31d4c884885924550d5e11c827e865f0bec174848d08c60cec19791fb069f12ac19fc5a700f50cbe197848d08c604ac3a487470e96) (ReplayFast.packedGroup 6 0xca441745ed805e117c80b80ef0e921d1c3d592610fba3a6421e43bb88be183a0ccc19903f50ce621789ae8333066430881c90c8a0ce48d383bb077a0c0622f8300877705dc2d68ca48673072417e864502ee0a442d6845f0d3a01ec65283390b6611bc21783bb08a905de22f802f271a21b4376807d02ee1ffc3fe87dd1dc61f9c21e843f1dd2493c2e982250d8e3cec2f646458c8a469c353d28d18d5191622f802f271a19143308e2d18c201ec2da833908de16b4217869f14e5191622f8c6b1c5e394472a846f0b6a0ce454f4611833218440e4460f805e183c80b46118c221bb42b686448d3f16cc03d841501d10ce622f8a71067202e20ccc1c90d3e066435386ad8b5a168c6c846a788be1834376419988be0a44243804f033212f421e87df0c6a20042ac86ed253216b461e41998b6a29c4243869b05223a6c80086f527be005c0f583230d0e0d241a1819925ed1a7e14880290d3e467a351c01f217e355c5db8d288d3f17448fa469d8b5a168c762469b8df64ef205cc701054a02e234bc5ad0b46394a2cac59500351a0e28b8ee902e20a9c9d542c184da09bc16082bf0d051a261b183148d0704149b7467982822e72337c4fd05b9164e25284cd0b2507e613a81f88c9f1acc35a844883f304fc0fc464d82ea2892322c1f103563cba312d289087e04ac74c874688531294237825f234e145c7748171054e196432b82ed0e1a17e4214861d820a18560058bb488533ebc214816e87f7440c0b7874083f707244ba81fa845b20043a5802921fa184a0fdc1fb03920fec8d3845f0c2a08b2309c7ff0ffa1f743f3843f207e11321fdc1fb0392184c6748c2108c60fec30accb50b8a1ff42bf86ec87f7308404a8cb507f63472309c2c503920a7424486330ba2184a26bc4a509ae164a309c45f091a1854017938d133e1bb42d686131571185661b86110f523632309cee30fce100477492bb0bde493c112908a8c2300a422f90fe8c1f10043a3460d8ffe18263ee93068b9b0c3c06545cb828e480a2e2c02f271a4bac2528d1a8b6710448d84595a37646d426784bd00a7039c0294593894a489c781841c89ff051c939932a886b0a4472c410d81de04321ffc275061e1ba41db43bb84ea292216fc377226508b69a98d1c83f7072416f81fb045a25d42ba42d18cc632ea15dccab005e4e3497584a519d508b64ba845f045a358c017938d1cea1294975807b0ffa1ea2116c46f0912117c3318d8d045a1d843f48ee90bde0a9c16882cb0bce0a4432b86550c6a292425283ba845b1f7421a41fb85be072415d809d0c76117c1ff85750b522a343ff87fd10021f743f3874b087e10f42e885d5097e164c60c8ad50052017c74e80490d96179c11a81fb03fa20e403d861b0dca13fc4ce898b045a26fa2c9ca8d10021d2c77e858d8cc6309a2baccf70adf198c68f43ff982e15bc67442bb8392163415d897518ea03bc2ba810c857725d415d86ed0cc6327c331845f1dfa1d243a387dd1dc61f9c21f843d276e363215dc48908be1ffc40087c90fba1d2c21f85d10c662d8413982a50dc60ffc15d458d92ea319c077810d0b5a393a2c5c6e7107116160a3812f188515be22f8a8d0ffe1f7421e843f0d2a20043a587fd0fce16a42b745838cc634922bfc5ad1a3d15d62d6807a8ae316f44dd42df839225d416f456f88be00a40868e9d009203d42df821f21ee19843ea456d8ba21556148929f211a13ca1ffc411027e3f2a16fc2df079b36f473b42df8cc20b4e3318ec285930c3c15383ad06ee0a4413642bb81d23bf464041e381de3e020e4c2df05a60b240f181c919ae1ec46f18b5f057637f403a875b0f3e4ea42e8912b1ea10aee13d8b5f1bf9078e1698e0b05be072466b804d08ba12a470882d3057631540e48cd705be013c16481e300ea1d543ff87591e1641040a585d127a62bfc6fe82938dc60a6c31841e384be2d3c13983ff1bc600849ab89530bc2192c3528fff03c61b2c74b8319079a0af414943ff84e6097c5a7827b1bfa0ffc9bb4551894a133216fc2d305bd0b2616982c88a9b04cc07e451f92de3e6c4af4505870a09ba27dc4a5083902a635d86b70c39003e00780a889eb003c2a644f3801e368206cc00f01b113be0078bbe89db003c5ab44eb801e465a273c00f2529135e00786d689a7003c8df44cd801e3f6a257c00f225d120e0078efe88f3003c7c7441d801e120a00ec00f00390ffe20e842320720ffa214c5330d5a3eba1ffc25f205200347b242f38e020d82169c2f308be013416942ff96de387a169c2f305a6117c8f482fe86c312341b08273155e10a21b0cd2d0ffe1bb42cc929a86770a8493c42ffa1760cea179c2d306c22d7c0e483611e9a336c654829b2516337c23c82f319ba1bb45d687fd05fe10fa1b0c1c906c10e6e889875285a70b4c15d839b105a41cc22f848d18a2106c9158f8304263c3c4098c2a87370b4c15d81c920e63052188c1271cb10b4e16981c9105a32a41cd845f07fe336c26290b514161f6c2008cdd08f2337a169c1c906c20c4422f84af04f635c41698d3c895f03a420d8d711a7d12069548dc086c30d84669439b850a0e6a23ec00f13790e6e007848508be4a2c66f89bd0c660e6c66e447988be12946708431a5d6169c3fe86ec872b169c03e43798ffa0bfe2e8908d25d50b4e915848d1f06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c2469143090635346b28c2f065201ec69e85a10b7612ac2af87170ffd02e6086810f02b2121c7dc80b9021e01c422283bb021a111437240b9821a043c0ac84871f7202e238fd03502b211bc4fc40b9821a111438f903501711c7e360810d090e043c296815900e211140bb85bb0abe12f43318c3d1ab6486c21e47199ebe467a360c10d021e05648a18071088a1b040bb4717897a1c5a373c159090e0a4409586e582b214b414884f31f262c04253412b8136020201ac1e520b2402408c8389003a00d4161410d80e21114086812b0dc3450c36fc1510f35023e0478f108257117c09546d78122269c1fcc09122f906c618e86a90c6504ae0878071088a04340a882e5021e01c4222810d03621b5c0958cc3186d04ae36b81b11ac61b7c1fc812a8dbf06c436b8d54836306c40878071088a268c08646d780e21114360810c81af3b8c3f380d68d87161c85a4261805e01b413046c1821e054435fd1530aaa00342e891cf087e0a9c7b545c5890e1c041528634821f043c3cd85c484c30f94130410f821e1ad60af86af890e0a448a9800d0d5b42bc6d1466d86ee2ea2312c15d20b910ae1489090836301c4222810d0cb606c219fc42b267d06261679222821f01c4222810f0219035e28b8ee90bde493c1f8822501ae0624336878a821f043c8a1815d067d18463ed87e71d3a00a43f287510092087c91d848d23ae034c2c3840121150cfe24482a303ca368a087c10f09120a7404889a721a5043e19f8db1021e0cfc3088d550c4a358a351c2911b4518961fc8efc8c230f4498387db0b0e100473a8de11ced0f460518303175a060c94480bf13c10cfe0878029091a0f441628091216a1f6c3f287df0fce1d44400844d089648ec02486ed267e034c10f85a721160cfc2008d3888731d843f493b687a3043c01f81b0821f043c1e890451892028c244829d05ca049c21c8c9b186e184464e8613a77e0c02308c6331bc20b9a21cc613060700bc18143d1821e024485a87df10021bb499f85a7067e0f448d387db185210046f08c4c87a3469c625433fa65a2f4c13e410f87a2184421c810f067e34ac85a87db080237846dc410f811a38ac4d3810f01d110e66208c75067f0cfc21c461187a2196c6208c750c2231da1e8c6250cb60f42087c30f08de043c19346258c4a196c0d88c488c4b196c31286978cc6327a312c02f00da028c85a87db1dc61cdc77481df13b1184e61b86118b3610e2304c08d09651716222807102ed15fe3318ca4898f060c43641b180e211140d8810c87f318243a4425b89120a442388da28363096c0d843dd82a23f7a0d8c3d105fa12240d88d4d052218cc2e883dc8363198c98387e50ea206c21e8cc2f0753198c61e425b8346096c17e83a9216a1f6c3ef8bad1dc61f9c40085171dd217bc92786ed01ae0a9c11285a7239e155484581df0ba20b2c1fc425b87a2096c37685a70aaa174421f858700f50ea663590b51bc22eb4634426184c21bb215dc2b917523b5432a42618b0e189212dc06d0ffe1ff419687dd1dc61f9c944843f1dd217bc261825a83634a4c0d88efd1ab507ee2a8870283630cfc735410d821a41cc0bb410d82ee043494982bb0392098401781b11e521b149c68c13184607ec24142bb8392098454688010e9605dc94981c9259a3042130c177021a4a4c0e48cb50afe117c37685c50ff907ee23b845f04c22a320ccc46f272904360bb8199039207ec83985a9012a0aec33083db021a306215dc10d184907ee68e866119ee41cc1d44199a0e63c641ba809a82ef07240fd8199077605dc2d685a308fa348a0bbc2bb08be18ec3768177021a1ffc3e487dd087e1744608848508de18bc65d86e30e0232bc20a833904be1884976813f061e496451c433981320ce215dc45f19de16b437682bb0ff90eee263819903f60724017845f271a12141dd8d210cc20c049df8cf88777184430983010ba219841dd848508be191431c80990b6a11bc03d85ad1375191624286391831184e0bb85ad1a4918469688cec8a0314b428044c78332131a307c52d08f117b61478b6a8a03056c8ed44c7997209fe32e8cba833307ec05c8198834f14b420e40b98392069c05c424f827e42e20d3c02f08be4e3431d827f049e05dc2d6859908fa328c00f846f25ae046c0d391a7097a131a0d3c43d0fb63b8c28b81a703560c3c99944c7a002066c217869f1bb605cc516424f88fa00bc22f938d18d211bc00f91a725ae1a5c017845f271a123443686ed02e61ffc3098dab0fba093c9548159255e10f402c89ce84ff18ec2f640b9839209fc22f83290172121c23e829d234e18cc9dd8c388187121c26940b988fa1ab422f84870dda1ffc3ee843d087e02e425e85d10c6618bc13986fb085e1a7c18e84c708de29cc4d78a5d0aae030c4fc44c7813626c44d785570a022732194c10d0b4616b42cc802908be11f41948749202d0ca63b587dd251210fc25e85d120021e8408d8fdd1bb509fe243845f04fe30b400f92d708fa469c6a78d571a9a104409f85a3261e1ffc4028b370f061f243ee87950ba21a8c21e81b90c5e09cc060938884ff117c31d848d0052043413f85ad0cce212480b80ef0fa21d243a387ab0fba1f9c944844d098e3b3213fc45f091a00a408685a3202e03bc3a487470f561f743f39289089a112c2638ecd04fe) (ReplayFast.packedGroup 6 0x118c0d180b91a0a0c3c1f286ed0e561cd427c84bd1652400c0938ccd01464efc21f8b1f0fc61f6c3e6873703de0eda27cc46325121f6c3f080d70ede131e0518133019110e61eb86c0844b089405c86f887af15a41eb84390cba118c05c8d1f0c2242d221cc3d7044b02e465a82251cd50f5e242861308610ebe6f0939b251210e421f423f88c602e42468ae915d6349468e83d70b4e12aa112c5a71975017e180863d0172017c112823f088a18f40bb830100be089405c80dd098e34845af811b15ce01b401484630892348c66583e5014604cc376872b0e6a0ebc3a387c70fb6012492c843e875f01b40148463075e4bac39b87b50ca24d02263c0b90e2608fe68d84c71cd50896036802908c612345d6843f09f23b8c3f38231045a3ba428b927f23ae1bb40c381850d6608942b987ff10021ef43a586490092219c11f87b889f3118c5d6843f251201b401484398e8e1ff481380490dda07cc9608438898f169c6914449858a3f242dd848507c705548758638845b3b8c3f383e30a2d017e180863d00be118c05c8cb725d232d202fc3010052118c222863d02ee02e42468cb70b76121465d85a10dda017c11684f92006329c03783e4886302e413f430188be111431e817701ba0b1405c8449098e30441808c210c8a30942528431184d191605c92c2860302e4180847d18490c0605c83010ba21912263c45f0172308c6088bad087a12f426390b51841131e05c84850b76309c80185a1098e304a224c4450c7a11240bb46c188fa1b02389c4850c251be623e8cb88dcb0ae4864435d81fe1df210fc45f091a1d4c3ab87e70e961f7c93f8efb204e10f421f821f06ba16fc34a87d48c7b20b406e45958cba328a1fdc53307f515f601781a30ad21652044c02f00d61d4c3aa87e7046249fc359808889df058437c4449a08a03721f4d34d02610de60b8853325a50dae1b5842c80a705140d18569167a4cac28a84bd0e361cb42bb81b9099e014a1b0c25f050a0ae48818ba905da004c00683f51ec90ce6277919e85d31854942426182aa072c50184cb0639038618781490195037605c844504c203740bb82e919ee117c07042e9817232b4017806d19c6117c24282e918320f94376807b0cba168419c8cfa85d302e4671848515b22e4c2dd846f00f6197467d868b01d20c3c174833989a633e2174c45f0b4211cc53340e180f6169c70140dd84c2117c06e8d4d01c20c6c1798ad681c342ec71540dd84c20d8419c8d7104f603a418d81270172037404b845f00f61974174857d0b4e03841bc8c4085d309ec07482f304e6117c2468c751cee0ba4554927f054e179c32b826d0cd6195425283850e250d8606e8261088a0724588836118fe31d219cc26101ba0ce405c807b1ac6169c37687ff10021d543ee874b00e63d4c7804339889201ec32e8d6508fa359a06ec44506720c6c38b833904c235c413d80dd01d10de698b886c81bb068c6b8802f04c2117c03d865d06f215f42d386ed10da01f43ff87fd0fba3b8c06b843f1dd2061c1f480dd1d9d0de6179827308be39dc31e8e75175a168421f83790dd918f6372831a85e7117c179433984c2111419c81c916220d846b145b38ba241b21b0c45f091a0d8438080e900f609ec9e7433984c20ce2224c45f091a0d8438080e900f609ec9ea43398672117c85d8d628673117c24683610e0203a413d92471f0648ac3ad87530eae166425e879f0fce1f7c21f85d102021122130c0b9067209843318cee889716ec4dd42618672198433185b30172112c613845f04c116ce3308445067205dc331844b0c7a1b0422f80b91a3e16cc85a463d8cc6112c360848507c2117c05c85bb020211bc808868b0b6610f425e91e12006049c23e8ccf1a46028c18145b388be02e45d68de11a45112e05c8cba86af01d43ab874b0ea61f9c22f922b1e1e1a541ab8efa86730ce422585b31ae2198c16582d51dd21d8c3a58efb18d916ce2d9844b867218f413b8d7107510ce619c844b0e3e1c841ac831b0cc60b2c7748ee30ffa1bb42a08e4e8e430ce422585b28e3f0ce42258d710b67198c6ad444b84ee1bbc33187570fbe35c422f90b51b190ce622f833906c21c043318c6f1ae2356a19cc45f0172111437782770eb61d4c787879f0fce198c1b08701089607242d9846f0671112e246845f1f0616641b0870108aa48ac08085d1097a11262378509099e112c22480030bce186c11a91848e2f04f40e446e7a56a03a2372cb2b02924d3407445298a521572360c0b91a491a2e24285bb0e020584875862e8a47003403243bb894a00bc77187e71dee145c15381710cae41d481b434f829e4f42196c51b12aa028c2914329a04a1852086c58f0a1e1b2434540e188c61234086834f01c2118c017806d091a1ffc3fe8801065a1d5477182310e962d9c8f9410d888a03840e48463005e12340868329095616648ac875523aa01d406b82d5273d0ca63ff88010eaa1d2c03a82d50091043699f859b0ffa3e0c77190e281734a4c0388445021a02e2087cd69235104360868071088a057c0bb40b982ee02e4824810c8173117c0868071088a043c0ac80b9065240d48a183ba8653043408780b9088a1b9a05cc10f021a0ca405c8445206a07240388177022603a409f8159003e421413992af0d3e1c7a194c0b90d82043408781590a5a)) (q (ReplayFast.packedGroup 6 0x1e7c3b781f91c290d5e6f291b51c8d06ee20b85ab036d020e27f802f0932017c5728ae1037613c466393250a36028c60580831a2a05c425283d108ba04042dc832709f614bc2988f5f0c6618bc1ab833d8e0642f433b9206864f129423d8a131086163c82a870b09b240947af861b0c4217e497041bb80be13fc67a907319ce13145718ae115ca18ec28f83270906345428a8153010a05341878275037614d429b8f5f0c5e1b8c8db85490ba6207440a87cd1dc626241da83b71dd2145c369840d0552061494e86268377017c19384831a2a2b945708153010a053413a830f0a2a13140dd87611dd21a0c1bb833d0ba218bc37185490f9e0ed219ec275061e053426087e30f3e1f3419e820882a70a3c0a986330a6a14dc7af432780be2b84017849908ee11ec1e8845d0202054c04281bb0ec21fa477485170d060a9c0b886570cb2179c2f98451099e1ed42dc810c837709d4187814d098a2b84572876b0f92032404f812306ee4ac468c415382a6476a0c5c59d1a31048e0928123031606ec0c69025064d147e02f84ff20e6339c2628ae115ca00bc66c8099028246d468a84a507a2117468c8575010a05bc18786e90a3d15d61478383058113fe02f8d8100be15d427f85c683df31940f78da88b1b017c6f291bd18c913fe27f805f0b12007c30484c509122c245868d431a62028c4108d83094a154420e852f0b1913fe2ba805f09fe171e6b08d530ac230d22c6cf5f0aa9162602f8cb28ac311842b044ff8aea017c2c18d611966354c6a18489003e0bac2628483010a360c187841104ea3fc427f881d10321b8c3cf876d16c217440fc4583998632ca2bac05f252632ca2b9d1d51fa203f21c3c173025e0e1a2b7c1731481150664a932318ad14e61538edf0a17028c18f90890e750f66017805f22c64c8c1ec44f199b22a6c66343878cda0e1a25cc02f00be45b456d8dd0891b00bc02f8ee325d645b42528d1488c7145470a443982ba0b9220fc29b00be13141e884a51676345437185c71a310f6673784831b690f5e312809b0cd10ea66f28a9b1b510e768ea8c4686b31c3436a8f230b120d5c1f590bd0a150d5e1ec916685e71ed4804420b813205bc4ac820b12bd087e85a87e11e161dbc3ed8edf098a3a242d78d83090634c20f7c461265902e6042869f1ffa37ca03ec2d505963be47c58ee880bf02e423181ef009a0bcc05c846303de017c3ee843f0ba21d5403a8273233e01f202fc1ef00be07b41ab80e9043e49221abc1ef0e923bec02f81ed05aa0d5a179c1ef05e601f205cc07d03de121405c805f1ae209cc86240b988be07bc02680b885fb0bf463c40b9873a30bc1ce83a880fb01f420f843908c607bc02680b9079a07bc18d846306b245ac6b840b983de0f5c02f80b909720c6c2468ad68973118c6b8827305aa4234865448d8636049c23182a1211a4a7c31890cb046a35c452982d517f9107e03e81ef0872117c02681ef06360e7402f8c7520b20a9c89c8279083e320221cc07d03de0c6c21c8ee31dd20a9c82c805e8873117c3ed87fd087a1504376407d80fa117c02681ee80fb13c421c84b903de03e403e8ad703de017c0f6835704f235ba03ec45f03de12340a7853900fa03a416a85411df6414c21e44f1887212e40f7839d24dd10e60f78073073a017c0f6843909e230da21cc1ef00e61d543ff86ed0b4e10e41ce8c3c89e313c42b744b98972107e02f81ef254a04c203ec02903de117c03e86b3083d14e691585411f0512e602f81ef073a01cc0f68539097213e42b7c357043d14e61ce84b909e213e634b8c7489e307bc03987570e96117c02f81ed0052012416a821e89732e0c0f74439891a117c0f780730ea61f9c32787550ffe1d5c3ef874b0e7a2134035802916f614e20cec19d0c0110c658084a708f10e6e1cd80728627495488a8620815305140a18e9480cb096432585db0bc202a401082a1132a0cec7ff885b253e0c4c37b80650d0e13c427e84ba87af178402f43af890a47aa168c133010507be168805f203a07ba168c3af05a10e5608084850bc20964319846f0c960a8488a84b885a302e41688cf7017215ba168c2d1072a07bc02f84630bc20a2c84683d1a5d64bfa1cac0b90aea0b44017805f01720f4460c85e104b211bc22f861b072a01ea1e8c05f017241cc2c642d181720b4465643958bce0e521d7c05f0603178411fc28b233d07be11f80b91972017c0f79073060230920f7c23f017207ba1ced07300bd08fe02f85e1047e121431c823f090a017c2f0828b20b240242f68a98847f08fc17e84310603017c129935712a6118c2f0848d20b2402415383c5222a3ba430c87630bce1fac93f423f8172017c222907318423044794805f20b20a9c4d28ee8844b198403d41ef8b0633ea0c3c28f1da905de1478fd881bb0ae45d484d71755020e4f5851680bf0c0431e80b900be020c6748e6b0b4e33ba041c083017218f402f81ef08fa33b2041c0b90c7a017c5668ad1060200a423180dd058a33ac655817719d24cfc2cd808300fa061c0c2839c82ef0c0405c805f0c7a33ac2318cab15a611140bb80dd08920f4465f41ef817218f4968805f8602111431e817701ba017c0f783d7044a01b4014846303460ebc11f41ef80be037431e844502ee0c0424283d7044a10e4269848515f616dc03685690052) (q (ReplayFast.packedGroup 6 0x75e2b4805f097234c499a8d86830f034c37787531dc609dc018805f024238546c18ebb0972105c29685010d064da40428377030b0c3c3e5412188fa00c2069c05f011200c40698df302420e54714412180be02240188fc901a637cc5cb8485088a358424c802f0b7604043458085248e05243a991611dbe0eec0b88e6f223a36d4296815520624ab480192d503aa075c25a84e303864992069c48509a639bc0698e290bc218cc6b0827307e5034e24284d31cde35840178dff04e609ec067d0af0109022602f80cf18e600a40358461006212147f68085011209ec9238f5b24561d4c3ab874b25663c3a044c48500be033c63984611c5217843198d6104e612640448074819f017c018848501a609dc06790f118ae30d40178dff09a63252067c0d304ee00c4038805f21e201d40678ab30ea63b8c04b8c35093200bc28b83bb02e232547778c470b761a2c296815502420e248024117a6361d22084c5d12059034e02f803101a60c0463240d78e020212069c03108c200a4242806b00be18ec7f6808504f201d47ad8f0f24561d4c3ab82390d2a1f9c3a590f71f02113c06984ad12da203c33988310b86175a067d0f115610286182810a80fb053c958403180be00c4736808300e236040508c9308c243c408b85e10516423403e82508143017c01880831cda360403590731c8a09dc37791390ea61d5c1538ee3014205dc04281490062017c0418e6d1b0241cc722827722720a9c03580710dde1d5c3a98ee3014205dc042830f021211bc28b81710eb61f343cf82a905562f7c5f18be104160c347598185019e080475b81df08263f8a067c23b059a1edc1d683b70f8a1b3c1be40a1805e017c6e780a31dde1cec75981df094a09ac13881870cb100c6018802f0932020c02f844501422e4c0a590652176410426291610ea611740e985d102e23b8c77482a7019e035c737851523fe167403d40cf8142017c018802f010601ac83287530eae12647718ee90a7236d415387591e16052c8b081712082174422290bb03a611740388df301320f647f884771cde195c32c81ef0e1a407c11590948143020c018802f093201ac02f814b20ca42ec82084c522c21d6c3a9875708c217440b8879f1dc61db477482a70142416463282771ed20cb404f8005188e033c747808506070c3c1678200819f01c40f785408143017c018808320ca1d4c7718ee913020a9c3ac8f0b0eae1db424c802f029645840b890410ba242ec22e875d098a03e4038806b0c76028406783270ba617547b480a501462ccc06b8b0306061fea193c05f01ae41646d48c0b1c8d035e08084a51f5616e432c832709f618cc1ac862e819f3b8c774802f0932017c04c8167059e0b2c4ac895b04b20ea4147820a8143017c018808320ca1d4c7718ee913020aac15387591e161d5c3b6875b0f9a1e7c24c802f029645840b890bb08c211743ae84c5208203e4035810901ae068c06782771ed200140508e8f010a0384187820104760b3407b83b7075a1dd436787c106f9033e186905916e6391c28a80cf13110c367d5822c81af00c404190650ea63b8c77482a7029601c402f80d704ee05dc105c099010a05bc187895b059e082a0f7c4830a663ebc092816f1da60f1c31840d7810601c4018809900be41943a98ee31dd226041538499005e052c8b081712176117406b84c520b20d5a06bc4a50a663eac32b86590bf21c34082909501ae417c7d7403180be3584018808300be42ec2308c34819f12c43fb8548806300fc04190650eb23c2c3ab876d0ea6017c07c904120e6354c13b81ef098a3b7c0a5806b161634c428d80a31f424c2418f8f690192031c06783ef00620c3497d41efa082174c2ea90bb08ba052c26280f920ca1d64785875d0ea601ac31d805f161207bc5868b0b045a360c28a932109620c0e84f854883df01c40f7845d094a489c04c8d430aea361c9018084845b120c2dc818f064d07be6c18b3d1a85035e83483290249020e02f84ff010639b4689805f2526391406b8c931dfa11843a487470fba3b8c3f392eb0aaa3ba434685ef08fe0a442e885d90bbe0a9c26785e70882473c1368655097a005c25d8f3081af017c2448be1003e035c6e780a30aaa17642ef85931d660c0c093813320ba021206bc01f00be1224661848305d6384c7598085027e4ae424a408389fe020c06b863b00be07bc5ca8b91056631ca0f7c4892526017c11681ef0ac2311c28d8135081907be278805f03de0f440ae808489e300bc24c805f0b1a15846238a9b18ad08b6244805f090608b40a883d10ac2325428a84f10ec23ba42e3c2a7239e14c6006915289e313142448fb70fba13042e88b610c661b8c1528b390a910f4602f8c6508c21afa116c4c5005e017c2c68561192a2b3c62b40d780be33d460f80d7198e302c68a84a503f311841e840d780be307c08484990c76017c2628561237a118467390b507a217843ed84770c5e035c11686e324f5020e27f808300be007c0fc84f10a3f049c82e8b3889e3017c24484f116061032278c489094a1074289840d85220ed626286350c661b8c2e891b683f3017c00f82eb010a05342448483198600bc26281f91be646d473741f980be00bc9498cc30912120c00f82eb010a05342628357098a053424482910aaa18d42e886e3098246dc3f187e10a2a) (ReplayFast.packedGroup 6 0x4844907834a81bb145c050805f09723852041c05f1c26458c6e740498062006c5af805f0ace088c02480dd01fe1d4c8ea808281bb00c4212829b05722ea49bb87b5264e1954303908c80933fec649401b80be037407d8ce700be32cc017805f010a344c1598cd9028e18ec00d8d15094a048460f846123061d1c3e387db1a3201249ee843e8243017c57281210061006e017849900be344c0a38adf0afa05f48b6801b236a117423787610ec613442618c1f1f6e1fac0f88a412656162c22642b380be00c46599045183e017c56f8ae300620b1431d82b282430b147e4836081f7017c09080fa8557097c237939906c1088e02684612691048606e8121044600c41628fc905720a1417a8ba906c20e2404a939306d60bc2111c05f010a052411180ff05531d4c0394271a08a3192111c031050a2ea41c5822308ee09463da932684470a1431c8f490c69037602f848502420374659802f09a63454042822319b245b40be87650f26346409f824f8b4a398206ec0dd0483017c07dcb0d00620b147e4804d08c20d8461a40dd80be4da4017824102421214296841d0916134c02f808501ba09ec72380fb1bc90376090805f010a00c41628fc900ee1d6c3a987cd1dc63ba4153852d090a0a148cf86830c6a177c2ec83770dc603741d986071f750906090822380620b147e4852d02aa4ab424282b9050a467c88182230c6a177c2ec81e90712037435d86070696109c176412180a200c207fc7e71dc600c42529227058a3f2424c802f25d6145c774845d02e20a9c32b86590bce17e42f9870d08a2133c2dc8f9f021901a607f806880a30ae414282bb17523b549938a8900a2423208ac4850c721bc414285df0bb2015c31a4083809a11848228c4680af2ea406e82b900a30e3458e403180624a4c090805100be015c66c8d1519ea00c40418cb3005e45b40be87650f2617845e28d19049e021202bc05100be3454028805f15c22b940188083090a16ec6598057198e0554867886080af00bc29080a303063bbc3b08783229a0452018c057006108ae252841d0a5e08aa031c489094a1074913855108de3d7c0318b610b0207ec85e823b8d921432115c4a5244e12244b4829101a5070e72c878e81a715447af863280c715447af833d0c5d015e028805f00ae018c6598b0d1612070c2968cb302b2354c6b08583255e007c94c8d4305d602141878411027e033c92989fe819f121418e86ab0df61592031c05700be3584242805700c6134c02f8d83019e30d46a18d311b0e03bc20b8240819f014402b86b50b11018e02b805100be162400f92d7010a121426990351a86354c698819b1b0605d413a80d280af014402f805719ea018c0678b971726070e14880d582b21214040809b0b764a5a031c05f00ae12140288cf509a639bc0178db51dde1d843c180630b8a01e624282910d5e368c0af809b08e1018e81a8bb71be5015e242807900c603540ac80570383026c81d405780be16ec0ac8057052215547c9924321d640c435b86b917f606f453d40d580c601e4028805f15ca339c60f8ae1015e3bf42308cd9091a1d1a031c079090a120c028805f00c6033c68a406380f200bc028805f00c6033e00f8a5e80c72b9457080af19b205f48b687650f26033c09f8062815f14b424285bb02aa400c87585630992132c31986f50d0e415c7d34089803e02bc8a94079890a014402f847d00f202241398635215e1bd4042827519ce1abc9b68afc8113014423e80790932017c04480d5192a391c6e88e1508c208f42b740d580a211f403c80d50113017c04486b51a2902260e0805f01121aba0e0c49900be339c60f8cc7047a11845934089824e057c60f8d9b198d01e6028805f011201e413990af010a09d46f28e471b52392c09685a5092901e6028808900be070470a8dd11a2a05cc00f92d700f10706028808901ab066c02f80a101a901e6042819b017210bc4bb8a1f013201e44f48187827e153206ad1e901a702e42178977143e0a4404c40cf99b242e468c40af8522007c2598f710172287a050c17d03810226237805f0b76040481a90111a2a2b84663868b0a42060c05182d10109018e280808480a302240288063072a00c2028c08900c600c409080d300be014402ac27304f2033a028c05f0b7604042379011014200bc24c80f90c7601d489c875b0ea60a9c15482ab13021e7c77187e70d16145c0428171030e11fc0eb86f500aa19540e18f1d04da076c314861b0d06014411c4055805e126480885e70be611447aa90e880a3404411a805500a202bc28785090c161d7c7aa40af8fce01ac26780af08a200740ef873701aa08aa11ccda91dde391a115c6b304023b6c18587b910cd075e242862f165a15720c3c485083a195c91a91a2814316ec2428b091aa61a2c13b86ef1b0e02143ad841302920c3c3e683b70dc618bc2e892351ef63baa031c187011200c402f806280cb430489c406380e211bc05081d70bc2008412c806501320c4c03141d7890a37946a9802f22c636a424193231c8d061e0c380d30dde1d4c771875b0f9a09dc018805f03ae350c0178eef01fa1404296808526d202e416f868283af01c404c86ef0eb21e4c3a98ee30eb61f3413b805f03ae082c042936908220fcc21780851b0e0c3c1db89970e5244544da420b890a1c041d78b2d0c5d)))) (q (q (ReplayFast.packedGroup 6 0x11941778465003601d43aa87ff0eb23c2c64885a7029641040fc93d3053631f21abc37b19150bbe13d8bc318f90b5e6588d0b05ae307216fc1830b36370a16bc027092601b42328d1105a3169c155c3e524ad0906232802700da0f9499f41bb861e396a02ad1cb00a904463c7878d0f063b8c902408982e6420a02ccfd11fae1d4c22e931880ab015400d80591c7635dc70481bb234e007c731811125ae11f40428ea104ea05f41488089217e066a0fdd15725dd0446244822b00363a7c8d38e63003e1224750851502220214152851f0769044674f8e091d42167c0be92a70f1e3edc08841bb803638246bb8d09037611f4750817d0f12372428080850286491c3ac8793049e3a920ddc01b1a1235dc7048bd1179a3a7c0a28fd10eb21e4c0fd846f0556398c04c8ea50aea06ec0b98dc883f7006c6848e091d3e05147e8875b0f9a2f3404282ab1cc602e41ff8ea482233a7c7048ff11d41016602a801b0392044424491a7003e07ec6a88d5f00b235ec2d1829122a618d409382411af24b5c85f85571ad634bc0cd82750c99090624482910a2a0ed202cc3e100b107ee08891a700360bbc02a83e10222016400f91a70912072400d829122a618d40fd92d7217e155c194842f0d3e066c1b08a2e83f70444244805507c2016414886350aaa177c00f9153024e469c0e4801b03f6090418682d08483072437181fb0522090408d827508220c74187842f147d0906148848902fa168c12080631d0507ee14884891cce39942d180638a2a3c1a02cc46f234e1224252847d09061544913841d0a5e034c7af82a516c2018c0fd86c902d242dc310805920650b462de82f703360f4c1b08a2505ae28ba160c0cf061e04fc4ff42b3828e0c3c7f884c5086d090613a84111fce1e3c3c687c91dc60ecc120922c82230f8400d811105560b42088c01b00aa0f8408882ab05dd044600d81c907c211bc15982ab01320d5c14790af06b21294913857505820ddc1b586ef0cc60b7c3a98dcd1dbe04421b5ce651b663f447b3811086b30a3c85781c907c2006c1ac82770b7a29121b0c17302fa372a1accb8f1cce15d43c48db286af0f8415581c906ae11f4217869f05be05140b7896286af0f84155822300ea1d643c9869f06520d64331845506ae3aba1acc0e91cce0d5e0be8ef4867b49c491642b380360f8456e836100360aca194c5ad0b463aba193c1a913910c4e2d4817323c507e626281f920810c3600f82ea80ab196c8e580548617130440d8ff8860b13148db43018a2a137a128c13924da4752120c2a7088d020e14282511751015600d824101060c046bb801b1a12398c02a8bd1179a11f475080af147a3722180c083003609041f082b308de04042dd9011015e1a2c116830108fa0aec18286631d5d0c163318a3d1b990c061168d5f1b6628f423e8e66845b088c71382791c61020e00d8241007e08b47318e3b179e35dc6848e9f179a2f4413b80750ea61d5c76f876d1d4a0bd475080831b9204e40368ba1098a42b4051831f018e119c0bf805701920d4c3f9802d25390bd628a859d09bd08b600d8241045a0bbe71386631c8508b600d824105660b7c177827700f608b42d38db323aa4c343ac42ef85de198c17a8dcd00ea1d647858ba109524c2217acbdd07c2020c67e8eae85df01d43ac8f0b00f6169c11693091b6508b65c783e10106131411642df9cca198c75542d19abe0aee3318d7e856733cc12dc6631a21090604986e4844709ec111422d8c5a399a111c27701d1087e24784931af507c628a8be682a70a3c2824121898a0c3c1c080c8822b0a3c07fd20902a5015e262913f00ee1d4c02b875681f71224148825b02a20202041c46f0459015e3b68f688093053420986e90f4e1f3c1ff403184f638a200dc01b091200c48d3805f010630d423080571a8601245af821f1b01012601882c51f92006c02f80571a86469c61a846109120a7431a86330d42176426b8d83010a01246c081470b3e14545dd40dd9b76045202bc0310036017c81e80571b01020e00d803101062d7c21c80dc8107012404180dd8062006c24480dd024e043a06ec01b091200c414e86350c661a841628fc90bb2135c02f80dd08c203ec8de8463076903ee709868f1d650376018801b053a469c02f8c9318ae03fc64a4083803600c4172815100a1015e018801b05ca05440938489053a18d431986a1058a3f242ec84d700be2c0c1da404980361224018829d0c6a18cc35082c51f9217646dd8056803700c480e805f009232cc024805f0062006c5af8d130106037460f408383e2012402f81211a2a03ec66c803100362d7c14d8d13058a3f2404187611a323edc3ee85ab0282131426081f9956a152a0f8c04900be00bc24c80fb19b200c400d8b5f0536344c1c38cc68243012402f80fb19b200c400d8b5f0536344c07f812f1786331a07fc59f02fa126428a802f22da1d94412857b0e0a1d8472c857d08ee117443440fb8062006c5af805f0092344c2b38c1f19660376230841e81071294913829b16be10a2024c03100362f0c12080490062006c5af829b058a3f2402f8499005e020c2b987530eb23b8c3f38f0b0a2e3ba415380dd02e20bd425292eb0cae196422e85e70bf21c3422884cf01f6025417786070c624a7c371858f0b3230240fc8c4681f7097c08282ed0846) (q (ReplayFast.packedGroup 6 0x98c591822d845a35ea131c4390ee6072212dc05b091246040e6c4a30bee479a028c0af00b6015400d80511916073402a801b00b631f4646859b0a2a08ae2aa85d1029a0c2a028c05b00a20736244822a80a302bc02d801b00a207347328d79047312241e041cd8036016c0e68241045b12241e08e66839b35ec2b68b2280a3006c057805b09120a7431985d100a23a9c6bc8465166e10fc0e480911e7d01460e6805083eb35ec7498dca839b016c057877313460722057c0af00b612248c081cd00261a8a0e6c4a30bee194c22d86db096d02be02d8489230214dc251922707c214d47af855500b5020e2d4917280b7015400d8083015e38ec6738c650946073402d8d53004e07d410cc13100e507d63a98ee309d608e20e6c083015e339c02a8c65039a39145ba801b1c76042c6a99061054e07d40a281391bca04546d441f580e61d4c771933b269d073605780831c8a339c042814f00aa319403987531dc6006c71d8d5320c24cec9a84117a0c20af41ac40af839a47a404180550036045c6448d09010a09ec5e681cd1aee2f4403a87531dc611f47509339249638240578dc8839b020c02a801b022e32246848e9f039a398c6bb821903ea006c5e88bcd028a04e470481151b9107d600d827700ea08f43ab874b004e01145e88bcd01de382408a8dc91d4a146c26281f48433006c08b808300aa32246848e9f039a398c11e8085029e09dc03a87570eda1d6c3cf812083eb09dc03a87591e1615243958544839b006c04181171a123a7c02a8c891aee009c0e6829b057205dc6e481390a36028c84741cd803632246848e9f010a09ec0a792470eb61d5c3cf876d050a0ae40268121046a010c9c982ed012a071c0e689c8822f020c02a811715c2128c2fb8b5b244e3e8c67a919d08d2004c8bb909d03ea1b2c26d80850c2e054c7af41f5894617dc5ad8653244e41848ce846922ee427436584db0f5a185c7af82c706ca1b6c36a86dd230218ac1c94117822e47a408b808300aa3e8c04b81f504e609dc7368c731ac208646da838304de004c8ce4219804e086411641f5894617dc5ad922720c20a9c00d80750ea63b8c12d899b051e11a42fb898d0c7607d48bb8263046a0b6430f836f130d098e4bf82cf06ca0dcc41b89850762263a08bc1170106021425185f716b6489c83082a700aa006c7d18097248e1d4c771825b04c608d411e8ab11926053c8a285d10e7a11740fa93610c3d098e923875b0f5e09ec153863b057e0b6c2098665109220ec1678983131a098c1b2826513420e444d542cf8be217ac0f085bf1db5096e6398d61004e3bdc24e822da67639ba041c0550036020c177825b19ca318c6a88027090a11941bd8fed1c4e08b403a91090ea60b3c7a742ef8106015400d836b04b630741c08c7100360bba1c0c01b00aa2d7c63e827b248e1d643c9801b00aa2d7c63e8c33155a324423e8c8d06fa07242248a3d18890df60be8143049d0dae04183e100360dac12d8add196211941be8cf3047a48c43a38ee308fa34349258a97198a02bc0e4437d803632c423e8d0d16be009c9c681c900a22b74224436b8106096c1b5801b091e1214232837b1fda088c03a8f830eae16843a58d7f246201ea1b5c01b0106096c242846506f63fb411180750eae1d2c23e8d7b2462399a12dc083022f128c2fb865316b6139a041c055022e020c60b801b18c6319c67e933b18d1020e08b801b04b638f46748d5506d6020c7159061054e26cc23287610ec61d543a5807505aa488a041c01b1c7a128c041436b822e096c00d933b1c79096e08b90cd1956096c2cd849308ca09768fd925684b7006c672933b19d5045e02a825b0702045c1b58ab709460f8483085f7054e2d6c99d8c9b091e0df422e85e508ae487c1a58c37004a1b2c77b87ad0ec209743aa86ef18e90df602684f886d70e0412d836b20c20a9c1ca436b8702045c12d846506f6358c1c6910a822f045c1c0825b00aa0dac1c3849309460ea42cd851520c217dc15386530e0a4674234802506fa42721d4c49320c20a9c1d486ef0ea63b8c1c68ef687534cec63b4387894630bc2fb86ef0ca61d4c38287f908d24cec84e8c39099e123c8dc40598926016208bc38104b6128c08b848f0b3641842fb82a7244e194c38283871f460ea43eb8ee30ffa495a1d4c3e108ca495c7c187ff04ee088c3aa8d3d23aa045469543878a2a166c2478fd11fae1d4c22e87f9070e427208bc38104b60dac83082a708ca045c1cac9b3074243b208bd33b072a045c6b243959aca320c1c6c02523390e0612d80550702308465a802720c20a9c91c84650ec21d8c3ee874b087e2c5c9114387899e15da1c0c25b09460f841b58381070e17dc5ad838d267632da1c6c5f7158e2c8c2e8919d08d245145628616870f009c1209061054e48e423287630e964cec6418cf88703015412d84a31822124c83085f7054e194c382933b233a11a46118025213a166c28a837da472133c5bf436b9f46096a1acd19d00720d621b0c14d27a10d668bb824d0d961eb21abc13b1d910b5e1778c7084b7006c16b825b0dde1d5c3a5805500360bbc232923105750bbe3318c9085af015400d82d705de322c1bd8e6485df015400d82d705de0d5c0268465188a146c64885a709bd0bbe00d82ef1cca0d5e0e990ba85df006c1ab801b009a) (ReplayFast.packedGroup 6 0x58414d8c051eb9035682280d4838f439c202826c81ab073400d82bf01aa10940428265059e1094042801b25061024923827b0eb61d4c07f87cd1dc6071c64a8d831d66127c3eb86e9029e0a9c1d98227850a111a0e3c425010a491c3ac8f0b0ea63b8c13d849b0e0e0d3c6498d81249629d43eb8dcf02e20a9c142826b1322005c16d81c70a26047a06ac2bf039a006c06a808504ca089c167cc1f1a2632cc68b8d150a2a009c12680851a26345440a823927a1093624f8ee317fe2622113d24704f61d6c3a987570eb21e7c3b68f0b044e324c6ba8c94844f006c13d80ff1dc6013423082271b063acc24f87d7029e0a9c14282ed046a0482113c2c51f92126c1a783571b022f9453a87d7249605c41538dcf050a09b413582ed0712005c0098227049a3e7c86840ff859e3ad206ac2bf058a3f2400d829b05b2307c06a8cb31a2e345457282f701fe331a16cc01b058a3f2415f829b05b2324c64a8c97186a2acc2ce80ff073a311c3a987f923dd0b6615f801b05360b147e482d905ea2fac6c18eb3093e03fc6e88b0323aa0b6c3a942f585360b147e482f51b022f9407f86d11b9d0bde925882923dd0bce7af911e85b701ac77187bb0c821f5a16cceb505ae0c0475c42c784f635d215fc65d039a006c15f82c71972309468e82411a410b1e00d837b17aa32841808c9c857f33b41bd8c6a84cb391c6738e45029e1ba471a41cd8dc20b1c00d82db039a0084804828b20b20ff419082c31f86443c19986a9078a0c620e6c2db00360b1c387809720120a2c82c83fd06420b0c19982f305b2073403d86f320121b6414582651e92349c10742658516402495283c9057e099216cc28b20121a642f0919f05b2083a179c3bf0e7d0ae62f082f883eb11a40fa82b885b71ec412982c7052e4d1c4a9900905b31b641e2870281a7034c397872314350b5e75a859d1d710b3e6ba8eb8859b213c190405b88ee18ba028c9f7064e279200dc05100b6006c2f082cf05ae4024145905907723d1410742638a76098a03ec27900f9096e2328b368493121435641a586a20692068c07101a1059e3428166847f11a4547421780de426a0f7c69d16ed02a60548bec81f7269c07d4191890a1a6a0c5c4690b9d05e62d1817882cf19f46cf40dd859a45ba055c469170d006e0289073047e11f411f84a5244e02ac028929300b6025c00d82f70bc20ca40b382490676096c38680dd042e0b640f2828b03164f7c005819103dd096e329860b0399059e05580510bc2059c06e931320b1059e028929300b6025c00d82f70bc2059c31081cd08ba3aac85d8d10847f01442f0823f00360bdc028929300b6059c04b82f282cf02ac06ec051051601442f092790c66423424283eb0ca6182c549820e8157014415085db0bc2006c17b8329211a0b6c913929f178a4a4c02d8097065e136406e83590492085c0558323097a06440f781671992096c67981d3109907be0ca81ee832316e47cf819103b50cbe02885e100360bdc5e2929300b6025c19782f386760bcc0e6433b9d4a3aac68890cd19210cbe028833b0bc20a84846832f0c1601441acc5e105420cec10783c520110d5e4a38e9e8317402461f818a86530f845e642ff8392382217bc2cf2676128c2fb832e859f0144163c28b24f1015602a82c7059e2a8c70a42ef81424f346a142dba44e18c437e90a281bb0374386859685b30b64396873113890b664da8729136d0b5e1df900880ab01549b28e18859f16942ce8e12858f16b45b785a11c350afe6f78131199d0af615e859d0b4e39ba15ece750b4239b215dcb890b46457215cd17709c20d2a132c95b05aa256212dcd9512b507360e687310e4a271a11cd007010902be0578454843f1c6c3958a6a83eb1af45b141cd936a1c744dc418b83ca0a2c10a40dd880e100c32c40d59a26062c68a40d3942e1c7450c40af8292053468f407995022a1433d87291505016e80e805080ab0bdc17f405180b6034c2e280d3003601440578bd1179a015402d829101ba035403c40d380a2006c0578bcd00b6122474f81cd054a18cc31a80d31d4a17443718ea10b3a49a20e6c0af00a2006c74f8bcd00b61224042829101a63a8428a814d076902be02d848923024cec0e64051843e006c057805b00a2015463181f51c4e08e46a8422d8b0e4c1a10fc055015e006c028805b043e0b5c2e280dc843f006c057805100b6119423e821f03ea08b412d848907820aea12dcd5f00da009c03d85a1055507d623e903d1b76072419481f504b602846e1425b89ca34ba057c05b00a2171402d83e100a202bc02a8489230226b4295848905220e5c57e800d0136057c8a940af89124604251847d053a18d491390f30bfa479a028c3e100b6122402a801b00a202bc152825b1c7a318c31980d30ba22c8c71f425b80b602bc15283e10912460406981cc815f01441f0805b00aa006c0578e3d18c638c46a8825b1c7e0a44069425b804e124c12d87fd1dc60d5c77b93391b4e0a9c0e4829104d60544298425b8b36495a028c3e100b6014415280d304b5098e2d48b9881a71224252841d0a5e489c069425b80b60144152848900aa006c1318bd504b6322c64685150c6618d42e886e323c9098e02d8051054a122400d825b04c63a9c755848f0b4218cc2e8896084c7096c02d8051054a122400d86330ba2))) (q (ReplayFast.packedGroup 6 0x19740e1804f234e0a7402f85c5015230ec6478c8502fa11a409f8415222e093c635878d061e3b24626852d02b23e4c0678f2103f627fa054cb4704b5013e00d85a10cba070c242804f15da32e402f817d1a1e370c612846d04be1ec46768b5f1a0a105409f830f036e1e3c3c687930ed61e647718ec9100645b4666930f0006000454380c9015210ec7af8f510dea09cc31a41c3890a337c8d38b8b1a92119403680271b86493405083e502b229e46f5418b964a005c8c74125811a014c00d865d0b42049473b8cfb1ace37e40be8dc318f2070c0c580e883870c348f18db8824b19742d081250cba16840f082070386469c68e8cb91a0a05f40c5c1470316073a103c48f0b42495c3ff87fd1f6e3b8c99c8d8b24fa35ca0e1c5a1190a309464e8c3b082a051c244829d0a2a05f40e181b683c3017c14d820703c2469c68e8cb91a1e11b40a08ff100c6205423b9318840f123c232925704b61ff42e88ee30c624ce437191f11b1507866128c9d091206360a08062824b123c66f8e1d1a9212248d3829d0a2a2e2c12092571bd61ffc188914280a7014c03885a1011a006c32e81251ace37e404c805f02fa39a46e18c7908da00dc773827123d2087c07441258cba014c2d0808d009e006c1bd804d08ba06345af81e10f62097c1038d731ab210540a1827b248e1d6c3a987590f9a3b7c3c9830f075a2edc12781b906ee34dc0b880e70a5a18540924207891e168400d817d0f1208ac0de845d2732117c242801b1d0e38dc543813d015201cc8b08ba30ba23d7c3ad80031b8e1bd43cf80c10c6a09cc103422b9b8a36b410fc37d1e86491a0f0cc3b190a06f61be814324d50636026845d06f612140278b5d0392352462e87b104be37ac5af8e0504f6029c07e80ff950e02a47af86f527b102a630d86210bea1b2427686870dea016a029c65d011a123c2d0801b01fe014c0268e771fae37e2029c0a908ba01cc3a987590ff21e4c785818d00a6362c1be8e9480a7123c2d08052831b38741a78e048317205c9e840ff80360b5c14d837b009a117c07f825f091e062c09e80730ea61d647718793031a05f404581b7054e3eea0c6c3011b15062e67e8e1c81ff2e2c61d8c9d191e01660a28f6d00b21b8c59d40d589be345a046c01b01aa062c04680fb9d72197c737408d831a197c0c6870701fe12240c580d500360734714808d02be47a4074829101f61abc8338f930a5a40c418780cf037a0b3c52183a314c9023615e8e6d0a2a023411580e8811b35844d3808d18e60bdc950418d81fe062c06a801b1ce20734724818d02be40d48f48c97010a08f413a829122a61abc006852d061e41bc0678a34831b006c75a818d009202120c6c01b1f66087a07fc0ff0cbe03fc383818b01aa07340f091e901d233d471482231ac2006c03a875324c636d4128818d0e2a03a416c8e2884a314b40aa80e91c52006c96a80cf176605241878a0683c303540c581cd1c5233d46b08e6d058e02145cb8fc9022a09446da40ff8316035400d8e711b0a345c0e6849d1c9209dc377875b0ea61e7c77180ff23d2021420992631ba606140b890ab0116000c1814185a5aa0ddc0a4818481ff006c377875304ee2fcc5f78eb501fe021408a93e11ba5062e00d80d5063219740c581cd01aa006c0f090350cc6359c71782bf18f107862d0818b039a035400d866303c1082623290b483c339dc6b38e2f05f2330c72b8db88317035400d818b0631029e1878149248e1d5c3b687531dbe3b8c3ad879f0146031406480a7087608241a681e10ef5062e00d80d5039a0b6c32e827105ea198c2d08cfb0316088c07480750ea616ec76f911d02920c3c1308db88317017c7348ba502c30f840b085bb03150b6e06a801b05b60c6632e86631cf50b6e06a865d05b50be673b824118f10b6e00d82da85eb198c6b342db85b6198c67d42db8b42198c16bc3011ced0afe036848f0b420b6a138c6631c5d035636b80d4843f3ad416b8d851cae374a06ad045058a3f240e680d50036099413882bf183e345468b870715ca339c0428485061e087c142919f20ce0ce42ef84a7063a11a4534421f84ca34542308d09043e121400d82f4843f16ec22e808519ce0c3c00d8d170e0e2b9424282c51f920bb4535821f0e5e1cd45378a6d14ca1bd4365842122ee18e43018f5f09b61162176c31525da0d8c53d42bf84e2006c15f82ed0cba3482176c01b0cba16847038cb905da411461242ed80da0b6e2329257004e0f9215fc01b04e2073432e8cec84e303540e682bf04e241141328085090a0b147e482db17d616ec142919f0c6a174487586f5069a05540ef8b7885b7006c132808504f612140e682db186a361438385bb061e0524923875b0eae1e7c3b6804105da34c43bb870f059d0bb6923875704f601ac290895501460ddc39d828521850b6e0268265039a0b6c383845d010a09ec242801b061e0bb417ac28520cd0bb62dd828508e6290a167c1550a5a0b3a16dc08504f6121400d8c970b7601d43a987571dc61db418781490da229d46e9817120063f9481842719c8e09c45ba8d53090a0b147e485bb0da20f8c6d442d982aa14b41878149059f033c50342bf803603541bd82bf0cba411465042bf84ca07342d0865d06f6006c9b99045003630ec64285bb04f60c3c0a48a3d04c23132132c4850e02) (q (ReplayFast.packedGroup 6 0x3854031811b028601cc3ac8793082a00c46e880d3036e166408e4125893e46aa08ecd151ba2034c70a8beb090a0b147e481651096144c2b1855f0dea1324142871881a738540b98d828183006402a801b006203040468b5f023616b420a865d01a5036e14281bf233d034e08d852d1a42050c02f80731d5a1d643c98ef5037205c407380ef194211ac01b91791ca209ec18787cb04be0ba202ac019011a006c02a40c18032023400d80550b5a018c08d84150cba34846ec925d0eb21e4c77a81731b1d018e8f4803080ab1974710403384f6029a018c019011a006c02a85bd006612248d3829d20ce00c40318eb3192a03040a084c501de034c0ab811b082a1ba488040d381a6284427e89d08183469c64a8b031ba204bc7fc9193132501e66ec8ca11d26363a031d1a70cba3afc3b98ca08067023402a8019006200cc7598d151fa21d647858063023613142e540638536013e0a28fd11e1a07e2019c031011a015400c801b0cba348475f81451fa21d647858033023613149644033853607e2018c08d0032006c710865d1c290066046804f00c6006401980310b8a01e414880bd82b2121494c812a80f302142d2801b00f21c1c24d865f1e6e36d203cc5a51ce2374c7f48bb6806300cc00c80630b4a013c04680bd0e0e00c48f48085085e1a7c08e865f19ea02140a182730d3e10bc296801b024a036c2178a0f0aae154c03c8a770a06445406089e2824b006c0e7411d890a006c8338a7f14a2197c67a814304f6283c0e18e28806302340278063003200cc05e80310cbe33d2018c04f011a018c00c8033017a00c48f4885f04e6126c38385a500ee1d4c3fc91c50cbe36d2018c0bd0e0e12142d2801b20ce47a4042842f0d3e217c5288a7f141e197c2ab9279006233d205ec5a5003639c468b8417024a374c29680bd031a09cc03a820b0eb20214217879302863bd40dc8171039e04748738405275504764dc8a0f023a154c03c8a77222a03060608a64839f29fc38781d6831b121400d9067215e0214217827914a102f600d8e71024a374c2d2818d04e6082c05e8084831b105c8578085085e050c13c8a4d13ee155c38d8a4e824b4cd47a1925c81b7439c2029241275500ce00c80630b4a013c046801b23d2021420a80db234e00cc383848500360a748338085024a14b40ac8a791f26033c790915725de283c52883a714c90496042801b027e0bbc0cd818d024900ce64b813f0065036e02780630032023406d41c38aae0eaa06dc285003647a404280db0e0e10542429067038632cc0be84850036419c04287b119ce0c3c0e79157062e4bbc53241cf94621a2451541c38036021406d8707082a06f4026845d010a445c6a9827b061e29443448a42831b121483389f10aae18d2092c2ef033604949418a2e824b0bbc0cd8a3281b7345c05ec1bd1b09006603185a5009e023400d85bd0032021420a80bd085e03540a386e927a229f440f870f0f2a29fc3838d8502fa093a06aceb50cbe39b205ec063009e00640428415011a16f42d2801b017a122414e906701aa3ad43838a7f1b0205f40fd8a3281ab0a7400d848920ce021420a85a50a2a051c9e8881501aa1c1c24d893b14fe1eec3208a5b05c6270206ac147234e006c64b80338066361205ec063009e006404280bd1a26050c6c080731e860df205ec0bd09361c1c2d28515028e4f4440a881f0ff21d742bd817d028e01cc65940bd8b4a006c75a8d170a2a051c37490d6806705f499c917b049d006603185a5009e006401980bd09120a9432f818d1cd902f60278063003200cc2d2865f1cda0c0467a40338b4a006c75a851501aa14540a0856d0615006614d808d00c61694027801b0066122483380bd0e0e16f42d280191f660bba00cc019146502f600d8eb50a2a050418585d127ad00ce0468063009e006c05e812509360a6c2d2801b276a00cc6898cb30a2a05f42bd930b104500ce2de85a5009a117401983011b0100ce38a85a502fa07445198095033606847ec83830066036c170852304dd049600d85a51d6a0c0468b40bd8b4a1c1c38d8eb51a2e145493b4063809e023400d8e17017a02340278063090a006c70b870723d202140e1829d20ce04942cc87350e5e073c6f282ed061e2994536836f085a0fdc1fa826c839f0a74011935704a6254c15c83691a4d049600d8e17090a0a748338707039e121400d829d16aa2d4c2aa81250c6a17642ef84a70dea155c3438a870d5d073e9498085039e37920e1c0630036385c8f4870719b207840e1873500c647a4142801b1c2e1c1c242801b20ce02145aa8b53233e0ce499886350bb2177c2538de50dea1a1c13d8a8709b629444ed8a2283c30a14242801b20ce3364042848516aa2d4c00d919f06724cc431a85d90bbe129c6f286f50aae1a1c13d89fd150e217a0e7c2ed11b9070e042828519b2121400d906714b209ec3d88de480c7006c70b8063017b197c6f940639c2601540e191a700c6021462b8d43004e1ba428a801b1c2e093440a814d0f4d018e14e848900c604d405e41c39c261454709805509be3362027c663009d0496244829109ea18d2029d04702c60a9494c809a809f0494029808d003619740278cfb1bf2123c2d08d6702fa370c63c8291003e4b5c074817d253242fc0938db9049e148408840a9a77e096a027c01b0b42) (ReplayFast.packedGroup 6 0xaaa186c05f0cba3aac013806d08ca12842aa85d1087e1f6c77192390c821eec28984f2861710e48ad42f9892612446c541cd8036073212ac0191a490736232804d04aa119480d8d1d19720be467681cd0496337a0e6c05f1a1e0c5c0e642f99a3a009c036846505a2349212ac46504aa013413fc05f04fd0b6e12581c884ff1974688425588ca013413f935305b6025423282f926a60b6c23285690cba33843628e8102e2095216dc4651f920c2c16d830d25d232da18bc29704a641f42f08ffe85b7128412984692126114c2fa829705b50c2e185830d0623006465d430d804e119432e8d23049b145499f824d0ff90c2e13f83ed09221194234907d002619746778ccf042e18fc2328285220609bc1538bb307422952181c0270e921d8491193a124710be62348ee10ae10bde06680bc81a336dc0688df502e64be206ec0dd04010bd661d865d18790bbe764811a85db16d49624245848a02aa16dc46920fa16e426e909300763ffc30185e30866141a16cc18f25a9037e7ce91d3056e037a0e7c6bd039d037e06f81a08097028c099830f00950b5e0a3813b01f909860b88260859f4f4461342c780be323a15fc14d0282314a0dfc0a1037d080e0b982028553498c15442bd83d609aa12acccf02ae348a122c6bb21250906247859b0af108ae00c8454840f040c91441f9803635f20eac01b1a91074629984f2839705c40abc4a102ad045e251811708d2114a0c2c48916d9055e8e4907c826f0a14136412f84a6192c88a89528247266c1478177070609bc00b81e903d60b0c92f83430662100c9698b2508f61bf458986368203028c28d812f0616130485881ab1e49038624482910aaa18d42e886e323be110a056c1470b3e0382007c1e5201200841c5800f015a09548874035a286008401a816881c305f49438c7a81af123c0fc40cd890a16ec057c15503962a1c3bb90eb09963f4a053cee50fb1019603280af1e360232032c065003602bc06680a700ca398c8608d61005e12645a18cf51dee1d843aa807500e609cc0a5814924f2035c73640a780ca006c05780a7019b017c32e8e68814f006c057808d00ca068c01f8e291cc63584738865b19ea03347368afb01d2088c9238753080211740ab80a71b6903362dc8d61005e006c738846f020212645cb8b93007e052c03991610ea605c47718ee9054e048c36586c9019a0a3c335826b04da40e400b81e903d60e148ec835c819b052c03987531dc63ba415787570eda1d6c3cf802f00da068c0748223208213147b4812101c203343bd412380e61d4c3f3850f0a22133c25e84510b66371a032c0af0cc6019203ec4bd1d350196057801b00ca197c6c24065815e023403e8afb010a40d4091865f0036345c751827900c9048e057808d00fa2bec04284130cbe2bec04285270b6e40d400d8e491a2e3a8c13b9247005e12643ad90ab03ae1f340b886e3030a374c09b8fca80fb0754839865b00f90356147906e80fb02bc00d8245015e023400d865f01aa361403585b9020211bc808801b1c923a8c5f782770dde00bc0a581d10eb6015c11581710f9a027c7478533024602141bb807c83ab198c05741578b7204040c7815502ae0752057c241015e017c03d801b1e36081a15cd059109e08ba138c54901920e6413840d39e36034a138c51b014642b418f8549018e032452b83530f8a1de4384426189264582128c2a72459090632d807b1a3202bc128824115f64da2120c251015e08e475b81390481094600d80af1b0e3af403987531dc63b6478d8ea484834d346ea41d19d4607446c2422ba0d61d4c771806b1d4636146e9802f100e0cb2057c65b015d087e02f8d0e83f3124c9e4411593520d32057c101003607e401b846b00f63d6405781151a3219846924115820216ec808807b003604541f0868b18de198422a8d931d8a395451e830f029237742968155019e28042548a02822b12142dd807b00363af475d8bf71c961a2c13b845502924d541878d870ea61d5c51e8ee30eda37544bc900300022832057c1f900f6006c0578d19044a3492057c01b015e19847618cfd1d8902be00d8ebd1d76361c75b849b006e04047ac8e4b055a1bbc3a987571dc64f843b68ef71baa000408a8455015e1314811420b9cf633f473b41f980f607e400d805f040f198475841f9803601ec75e8ea517f634645fb82070d1607e2103cebb00363af475b8207022a37546058d86822b2fdc5fd8114840f01ec0fccc6f06aa361a0f0cd61030636d20e8c55b00ed073e35d84588387499c95489f2837f30ac0ba8c2883730284043418d80be32c20abc1010b76055481892d51eae321c30a412b893a14840968111227503ee19982c281a7017c68840c1861e391203cc13f1395018e2328ca280ab39041878e86806304c468e8135199900660188019003603ec018801b00320c62018c019011a00c42428063053a015470a85c50236105409f80790a5a056453c8f931e42033c7239157061e42844ff40799c2a046c09f91a7192a03bc00d8eb91ba201e406981b280f31e3477181251b0501560318031053a469c00c801b00aa16b403c81591f263c840b8865d1942370c6c740798b5a19748d3807880c700c400c80c100c614b400d8beb090a0b147e48285233e11e431a84a70dea04765438f5e80c700640608d15011a))))) (q (q (q (ReplayFast.packedGroup 6 0x2540e581ad1849072e96185a9012a06b67e8804d0eb21e4c250845d08a60a140ab8171032e06540db8409179105ae7d18c7c80bb02a401980d100ba05ac14181cb00360cac00d848901062f6410b81ad189631346148e59180506b65ec80830912006c118821d035908c62448083042e2f64037801b01ae18d472c86e30ec2208c2a388151dbe1eec3f7863f238a30e210bcbd9185603f462d8ec9035b18d440a81ac82d7072c0b581bf812a066c4ab81bf18b6312c0b98c388397072c6408c59025a31220e5c2d70b0a314a02ec0d100ba0a0c01980a90036122402f8da30026072c83e937d0cba323a0e5c01b0656072c32e8c3b189a1b1462e41cb98be30f43628c4e81d72adc1908c8a80bb00cc06880a90036053c142801b201e05ac14f80730ea63b8c76f80eb0d4e09ec6298c81188630c402e87ee81d70a148a59356806702a407581cb1f9200cc00d852d08f2129c06680191585072e07580d1207a00cc11580330152085c06880eb0f6202a40688033046200cc05481cb048a00646364245a48a1d4c00c8063189e3b2461e403381d603447e482450066096e16c83891602005c2db818f25ee055429392ad22060ad47cf834b084e4bd2122c0eb01a240f407580d101523f2460d805f18fa013422e8244806703ac068903d01d603442429331015203ac19281cb0066305c616831b18c5072e5488133182500ce05480d101d60c940d181390152117c7948c33006631120b6c05f02d903ae06883f901d5053e9618c2481d702a412d821704b602a406880eb0396053c12ec019193d053e00d80a9029e01cc12e8759190a328478593d11949053e0a7822a84bb02a4039865d0eb23c2c0318bd5160d096e05480eb0036096c02f83ed191d096e32e805f07da32420e5c1cb0463013410bc019184d072e02f804d02db0fb460e40eb803602a40d780a902da03ac0e58c21183630446118ec9102a0b3a0e5c0a901d6034400d816d039601cc3a98217043b30ec7648ca0842f01cc32e8753042e0bbc61e4217987a0aa403141cb839603ac0268c2118220cfc611416d803602a40b681af989a1974627416d815203440d7845d00be068c0b68c1d186631f4097803318c505b605480d1035e006c0d1816d184a30ec6428033062e31aa0b6c0a901a206bc0b680eb258603440548217062e4a3210bc5b9038a034413d8285095227ea0e8c0730eb23c2c6e38ab50a9104e602f8138835f06bc0e5c04d182506be0268c21265a306a09cc04d183903ae50a81390276306a068c0a900360bf2054c0a905da006c02f80d1015206bc1928e6881a302a400d83cd003603ac054846501a20aec12d825c81a303ac068846505b612840e880d101d602a404d848908ca0b6c25084cd003613742448291096611c41358afd04de00241bf822f08b503ae07580a900360f32075c1cb034602a4232801b04b609840368027042e42d43ed87e50fbe3b8c11887511002416c91c915524464cfc10e83f101e603ac5cf8f12842f009c12d846505be39ec85a82170fb619044294261a5d235920e5c05f01a202a4232801b091206bc73484a107da36e485a84c5265a04d43f080e91e160a9425741af815236f2068c0a905da02a413f80d119ee334c054846500be33cc00d8cad0d8a3a040e58cc081a3433400d805f1cca37d42328e770922358c013938301a249340ab81af04c109fe054827f05db006403d427f8152119413f8cf700f6169c02f8cf307da4c44660427f815201ec02f90cd1cca197499d8e7684b712442478e7a839b168422540a9839a096c13f82ed0606121c05480191b210c0e81e80191a950bb613f825b039a0bb4077856d1e5d0bb681e829d08ca0bb40ac8fb31f263c848ab92ef27524e1418142eda07a03f4051903d01fa006435781271b3a388a13fc1cd04b640f413f801b00be08fc17683198cba35fa176c23f1af909fe0e6825b207a121c11f81c901de4efc797425b88ca013412d827f06210b46405884084ff096c13f8019004e1194691938d19c109fe12d81cd1f92006402f8d2315ea2d7c11583cb1a220334667425b88ca01340e6825b04fd0aae17685ff11a63a6a13fc3250319096e02f81cd1f92096c00d81f084b70734192827e849b12142348b6d033d08262db852709423ea405541f195da343c17685b50bfe41f426e8469080e05c48bb89e10d962f5a0e6c01b04b607347e48209049a035c23282ab08ca0b9421c812702a20b442cd81f085a3046c9968d348557183499f8e331a8d093602f824d1afa128458a8318849b1b5c2488465049a1834719424d95f20c840e4420984b6073423282ab041209343b992e91c410936232824d0c1a4bf2126c019004e11941268e228413073412d82ab0412009c249806d08ca092c23281c9062e38941688dea8643128418c42f9a0fa0722104c1cd04b60aac013849308ca08243ed87df1dc6200491c92fd24ae072432085990942137473e42ab812211941418f3f2169096e15581cd05f2362436b8d45077a096a17cc4650556009c0e686d706420be42328027091201b431c85d1087e3cbc3ed87df1dc6200482d923924ae19040d587bb0ad6386a190ce1d271a3afa155c1cd0dae0dd415593a2863312242668555081613ca155c2ab1c9a0c3632e8e4e8557009c03682f908ca0c3470e8ec30b5a) (ReplayFast.packedGroup 6 0x7240058f1b006e11b40e7849307c212148f4919f0c6a08ac2e886f504f6047408d414f80362eba088c1e9022104e60a480c481f7006c06880fb003238940058139234e04ee07d8019044904e607d801901a23382099c48922a62db40b4412d81a20722091c4c50cf1047e1878307098e10ec1a640c5861e032c062843b000a0d32075c48701d5046e07e813301463b2441a87970f0e3d443b28003037103ae29680ea822f06cc3c880c4822317ec15a82328203131408040fb81a2002c78d81c881d705642b140d79e36087a068c00b00ca024c005902b00c903362968430817b197475540a9a08a0192053cf1b0015023678f820081132da42ae408381f64442031c5a90b46362202cc011004a45fc7d74031a4ba05cc053400b803602a402c806300163ecc01880a90036018c0058c4d0106411c0448b5f01350226018801b0152002c55d8160810700c4054801b00c6002c0518c3b193a4cbc09a8b0f19420c4c0448c5c801700c4054801b00c6020c0468c4d00160b1455d83e105220bda046c08300160b14018801b01523214031801b18760a441928ca124320a9c8e7800d08e24db484240838062006c0548c85193a020c0a68031003602a4031848905222db465085150b363c1a041c01b006202a464e800b058a321461d8063189a04ec99780a3161e020c6504031806247a4330800a811347043124083a0fa0176148803a8063198403180a90062017412e80830282045a041c0a901190176031844501520f8402e845d1066002405e80eb00164174093808280bb1284031800b00621244054805d017a12ac3ff8783049630dc7d984f31892144c04440bd806202a405e405d8152017205ecb9904c64ec2031c063003602f4054857e81874a94091403b802600ec137826704d502f633080628153034405e810d015102f606b91e90186034406b80a9058a119408880cd0136046c21f85d1090a0a442388bbd017a4f7a08dc46500361f7c2c3880103aa4c3c6c740cd8222034406b80a907c2006c3318ec51b2608ac60783cb019a3772088c32501ad030e06880d7018602a416284650036025c65c802702223484234938d1a4a073466f41118036017c1f081f081cb402482c847907fa443206bc0c301520b1400d80e501ae034408883d70046047c08d8e4c823f006c096811b8036198c16583a11b250446232801b0222347206bc0e50152034406b801b0152047c06182c5023604b478c91430dbe026a08fc2cb023d04b623286c31ab1047e1d082751ae5039606180a908ca006c06880e51b1608b468e40e58152047c2aa8465003617442f0843f0b0e03946ac411f818602a408dc465003604463618cb8821f006c692410d80be006c071c6631d61030e05484650036030c33080e304f2043c8d98d7281c7119403a87531dc61d5c3a580e30cc2006c086410f88ca124c16582d523fa1f5a086c6631b25038e0c489b281af006c16940d18cc202a2061c0a90036198486682d2811b006462f4063801603445af803100160344054801b0656006c0a7829b00ba16a4027405d80362e2a018c0310152006c02cc05f00c500c600580d10872002c05480310f8601640b6808c80b34d3402e4031801603441328030806704342c8403181a23e8c068800b01523f240198c25193a4cbc018862d109a328422e8058806700cc22e805900ba02360468c2680bb02345ea8ca30602327a02cd3b50942114c26e85b9040e4d2a019c04d2585002e02c80d10152017406181590016121c02f810f00c5002e7e480d10066016402e80c3090e056429682832352002c004800d023e4494432823f22ae06849bf834901c62a1c23484590bea3d5411d86868187006c02f80a900c6030c11580a901a200cc0618b8b050a02540a782f501ae044465081bd194904460a180730eb21e4c3a98ee30cba328c2d1817d0395030e192805880bb017c01980d10152046c02e816b00be3e8c0e48c4518662f1c646812d02e61484088824f1921017608d80590186017208dc0a90066017c08d813900c5046e0c28c5315422a946218c31190a05e408d4185835e061409680d7035a30ec650821d194a05cc3c6824e835b06b432e8ca3157a2b040bc41ad987230f42d18f62830b035c6158c5d18b6028409980a304ae190490a41398066016411f805d8036017c054805d00c74d6c163405d8066016406880a9064a018c02e8c5280c70a1406b819b012a018c6098c1518463044096852102ea168c0df811112f625c40db8557074a25f2031c0d7029201cc3a987591dc61e4c0318139189630a405085a3039504e60398753043a21ac2ca4063985603f47648c5a80bb310c60d8c8510d6046a02cc0a900ba0164031825d00be06146454063815200cc02e805900c60afc08bc5a90107131407040638392122415f8b6d098a020c070405981a202a47e4805900be322c08b832a80b3017401980d101523f2402f805918fa3e8c0e28c8480b3006c02f8b8b027201641638c33002a323202ccb8b050a018c6128c3b00b23282031cb8b00c6308c00a8c1080c7035c07c804d0cba06b400a80628397022c0db82a708120bc20d6cfd10eb23c2c3a987f9028e01ac2d4805f18722a5428a8f6d22ea465412186eb097e188c31f88270af60b442bb41399716051c0d682c7027219749be41ad8b52)) (q (ReplayFast.packedGroup 6 0xc66112934d037d0c4e142826b226a41da11cc2390b9a0212050c0a104550c4604f80a3160206e2186c09f01462c040df40c5829201349239137018909261428248860f033c4fa430381de0c0a03cc159010a0a1c03c4303804e08f488d4287890e0c7435286ab050d0c060be81ca822f05cc051811685fb05cc0dc42fb897a110217cc78103c340241c4800e8017002c0f040c18016030211cc00b047102e600580b885ef002c58142f58016217a178c00b16710bbe005936885db002c5f842df80162aca16dc00b16690b660058be4810b002c04242d780162b8216ac00b15bd0b4e0058d1685a3002c57142cf80162fa2166c00b17c50b2e0058bde858f002c5e742c18016385a15fc00b17f10aee0058c1e8553002c66c429f8016331a13fc00b1a31099e0058bfa84cb002c5f9426380162faa130c00b16a909760058b0c84af002c2d842558016119a128c00b1ce1092e0058e6c848b002c5cb42438016344a120c00b17c108ee0058eb68467002c759423180163452116c00b1d7508ae0058e14844b002c64a421f8016325a10ec00b1d69085e0058ebc8417002c73741f9801637ca0f8c00b1c3107be0058e1283af002c69841d58016374a0e6c00b1b51072e0058dd08393002c6e741c5801637520dfc00b188d06e60058dc8836f002c6da41b380163a8a0d7c00b1d4106b60058c888343002c71d418d801634220c4c00b1d3d06160058e6282f3002c5e8416d80163a920b5c00b192505860058c98829f002c62b4143801631ca09dc00b1c8d04b60058e288257002c72541238016319208fc00b1bc904760058e448237002c673411180163922087c00b16e904360058cf481ff002c57240fb80163612074c00b1a85035e0058d5281a7002c6c040d180162c2205ec00b1aed029e0058c348127002c65940698016361a031c00b1ac1017e1bb82a7026d00568378a348017017c03180150036002c0fc8f1b0032364a031c66101a201a405e80630126168c00a83011ac5024e2d18569002a0a1400c804f1b1901a606b80638cc2017c00a800b00c6357c78d8d6480c7034403480bd002a024c03180fb1b11024e05380d280d30054005812d006e01a4032809280d3002c0968037002a097c142811100d2024e17c8d4680d3002c12f846d006e073c1f08093275e01a205ec661017a0344074886b01a636f4005846d006e073c2b48485002a0f849ec863900321bd408e8d3881d302f406bc13b0ad200540058019208a352a05ec0d3064a02f2069c05f002a0c6205ec01901790346330800b01a2469c6de40d181a2002c78d80150621034600a818c817b00541928d90802b002c8398014806b402482c803503ca01561e182cd0419005600d800b01a2017c00a8055017a034c29d80d70cc603a40be90f9021903a6068805f002a015405e80d30a76035c7e887590f261d4c77181450b520cf206bc01b001639a478d820a81a703440d180bd002a017c00d80d30cc63b0c72a8eb10dde09343a987591d8a07bc771879302fa04f419e40bd81a2035c06980bd0926048a05ec01b002a02f4071c0191d89035e05e80190036005476180d1002a015405e80d30032068c00d800b01ae007c96b811b085e1a7c22a8e551d8a05f40958ddd0a5a056416040d7802a02f400c810e81a702f400c805500f502f602a801500be006c0058f1b01c639a202ac01501a2006c16280bd00aa034c00c86671092203476284931fa21d4c77192bb0ff2017c0be8d07048212fc26a40d381a2015405e801500be006c0058f1b1d623f443aa87ff0eb23c2c0a285a900be006c027904105364f4c743405580aa006405e82c50036005452380d10236199c4248c0d1d8a05f4763813d26462e8c07887530eb24bc47718793245a0f9c0db4055817a0054068805f0036002c78d8e411d5216d42938b5f1d0e050c13d92470eb61f3475881d7082a1b8c02a83b6817b002c8d380150036095400591a7002a006c06b40158cc2197403d80d101a6013425480fb01a2017c07480d30926005402684a901f202f432e8ec118021e240be814f1d8e375c115875301fe05da00ac0bd0cba034408f80151ca5047e074830c81ff3b8c12840bd81a603a400580d100be01342548f1b017a03ee142804e81a7002c8d380e90cba03440698d23002a347a069c00b234e197406940e98cba198403d80ff009a12a407c80e9090a1974068805f092618e48f493d908aa1bd40a180730ea61fe407d811f02fa1ac40a7411f828601cc3ab876d0ea6013402f83e11d5e301c7af8a87023e376a07dc48527b21bd431c80ff01d21974068805f07c2394c07d8b810f123d7c5438dae829f05f40368143248e45843a98759005600b477187f90f26022c77a82b10c82191c207851c81ff198432e807b01d2121432e80d100be0f8400591a71a22348c57a8af315de11bc12f817901fe333a074c65d0cc201ec0c885b500163c6c07480710a4e121432e80d100be068c1f0863923d24f645ee85d921d61bd42ac868709b249d40b240e98cba1984068805f00163c6c68891a701d2389a08dc01b0d3903a6005801f25ae03a40d185b503220c74187807b085e1a7c2d68a6081f7197472140d18036034417d80fb01a2053c00581c9006e006c08d907d0032389208dc00b0392197478d82851c46046c67e8e1e8237) (q (ReplayFast.packedGroup 6 0x21413d830f00a20314016828501ed00b67638fc900be021406280f1061e09ec24f87531dc64aec3ad879f01f2010c28b808701160b1c001802d05621d148b4820081ef05c40d48ff3017709bc00b835a80a304f4005807102ca0a144fa8315258e3ddc1b1805080bf3b1c3a98edf1dc6127c05d80f3037205cc1ab805f011503ce9da8ec70ea63b8c021801b22c63ba402681bf05b60a9c22e8b05012d02ee76387531dc6127c05ac177054e36fc0458ee906f206ba03ac075036d027607381a905d20eb203ac2a704d204b2021c0430036002c03a87531dc6027407782c121c207e204ec04300ea1d4c77187570e963b7c013803f0036002c023809d03f209440e99339153a127c10581b720b602ae0b88156813b009c03a87570e96011c02187531dc63e0422e8045046a00fc00d800b00e225e411e82c10366044409e93390bc2038c1268833013a0a847ff40758086002c03a8ec70695010e0058071007e025400d80ab0582127c1ed811f050a010c8f481ef0296131490581d102e2144c28d92d301f9010e0268085018a09ec1878043255502ae0268461001601c401f8095004e006c0778ec726461d4c3ab8ee31dbe1db454e80b5010a04e405540b5804e3b1c3a98ee31dbe2a74991804d08c2002c038803f012a006c05a80ab8176127c3eb905b054e05c482c80aa81770f6c08840b5871e03bc0138ec70eae1d2c02282350ea63b8c76f8a9d0eda04f402682c5001601c401f8095003601b411b8cff017602d413980f3093e07542809041043903ce77687d6817710ec0d280ca816b00143ab87df0eb61e7c05d84428157068409d81570399025e140832304be0c0408286cb1b4a0b72005c0ab02fe002c83287531dc643843ac8f0b0296131404b85151ff2167407b807a812f002c05590410ba241943ab87df216a11840bf849f0ea63b8c3eb82a721c23b7c0a5920b02e2006c013803f00da025c1af81850b7204dc2858639037245445094097801602ac0bf849f0296482c0b88097015f00641164097a082174426285b9209e11ec289902d03d1002e0bf849f015602d4005845d012e03cc057824105b208cc2dc83ed094241f426e90930262004c01c85f500e6482c3a981711dc600cc87081030626092a057c4850b7605241678263015e05fc24f80ab004e01b409881cb00e6028c3a98ee30e6e43843eb81df220a082a0a4c17f093e02ac1f685ff02620da2079c17f093e02ac013803f00da06241af831115f6021492487531dc61cdc87087d703be44140c24097801602ac01f80f3012e0c9c9be40f38ad202fe00c823a812f02ac3688097064e071204bc5bb090a15a40bf849f003602ac4ee8155256a2a1c3bb80850df61bd43878149241605c48188525002e1af4179400b816a05fc24f80ab007e01c40268f8d012e0ab412581850b7611a4192836f0416482c4b28155001502d600d80ab088a02d42b486d1094e11840bf849f015601347c682ad0496183c0db40b582fe02ac05a87570ec64384230804d249201cc10583e9010902d60bf80ab004e01b43a587df1f02118477d843d01e602d405f873b06a61cf44268695043505fe00d80ab004e01b452382ed1f7a08643a987571dc63b7c3f3874b0eda1f7c16f813103aa1b4405192e502fe038c0b881810b721cdc0ef830d043a08240d984991dd23e042308efb1fde088407990e50e790c367de90b5098a117423080c70366039c250806b09ba00ca16fc01b015608643ab87df05be08740a587591e161db43a98ee305da291c013806d216a1314820846103660fb407191071c024c7415386cd0b821a4482c87f5022219c40528f6885bf09947de84850b760554875877720061bd425e8f55087a218c23081b28433006c832821d0432492404242198b764ad410c418b8cea19fc1c5818a83d3052c5e540ab86d602ac02640f7850a0742055c45d06d60b147e480a900da0b7c07b816b222e2d7c0b08123010a0064923830d01561d4c0d6802f0e6e077c12d824881ef052c262836b08ba02a407b849f034601cc3a987571dc61db40f4844504aa1fcc3bf802b1dee0a9c142826b03a2004c83e8515044907a60a580730ea63b7c77190410ba2131429d836b0152006c0d68ee9054e440c09b828503d607a41bb863103a2180418f86d90a2a185c18c912686d70dac1a7436f82620524373436b81ee02a432f816086a7457c76c40f781ee0d4c822834e86a7006c10f40f780360b14032821e8057000401580c701920d4c07b409d813a02140b7841112c63fd44a8436982e2482a102c233039208140b54109898a1f6c40a84c10212152a1b2cee30ea20d7213ed32d04fa1094042435d8a2e3ba48aa8bc124450d661198bb703910d5e051812924a10c0681c8e9681430c040504351879606da1a7c06502850d3603282248697106c0fc434385a607543c480e2867f12f48d7433d83aa458c0d94055a01241640f2805501050cee12581b70f12458c105832503090ce67d981b686671d844bc42fd9db20bf43ec430182e60c0206fc0df1fc10cc600c81c50f1208b2197ce57037d0cb601080838516402482c81e520de0ff40414121829a0482195c2851b450c4e28c831282af4cec0ab43278ad200620b3c68102cd0c8e0f4913480d7176488c405780d6015a18ec4c50b5d0c6e09690e10245) (ReplayFast.packedGroup 6 0x1c4213842101061284229934a81074df437483bd060901c62dc84c5026a028c28d809100e2076c07380c70ede1db43f08819098215242e886e316c101c62dc84c500ba021409a80a30a36016424f81a30ad201b40b891e3215a42c43c287871dbe1db423a88150192188c2a48693061e1ba412b882b0fa2175a02ec135014602440ae842503b207740b880e72019016602b8fc90b72006c128809100b206cc02e802d04fa0752016c091031e05447ea802d1766284a02ec45d08c2018410f40598036015c128809120fa00248ee40578036015c83e82c500b9015e16280650036015c10f81ad005e0ccc02c8b65037d01663c1876b1f6e131428d80a3026a4c24138831e80af009c0d1856900ae291c17681b30932118485a87db0fca3b8c76f87511dee0d7464182a7063e04441448fc480af43843b087dd216a11842448291006e06e428d8135079d01464d290e0808710ac0db403782a23e4c1ee40318046020a016c15123da0f72015c4c50982277c06540118b4a3d8a007c4c925e5002e005800f002200c413b802b005a04f403b87531dc63b6432f816c805b0d5417f402b801e00c413b802d0022002c03882c50132010c00d8037029e084c235875b0ea61d5c3cf8ee30eda25e401580030002030c177808509023d4418789a9133100de0078011006209dc09e80770ea63b8c63d802b093e0b1400d80c301e6197c1164031805a004424f800f058a006c005811f1d8e00c409e8753039a0d4c77180c3034231ec079813a805b002c007802d0ec21d541099165005b07940078011008625e476c8025005600b419481ad02f200840f0801c805b00ac008800f0fb205c44bc80250086002c028802d006d01461308b5305f2053a01bcc7b059e098c17c82248057004400787d902e225e40128ed90086002c050802b005b17fc043402b85fa0bfa008c00f058a006c00582c11d8e1d4c76f801104f209dc04281110186402401681d48023006c00582c11d8e1d6478587531dc604f4021821f00e2003c1628099002208741018ff103aa038c78d81b3093200bc89c8517054e05c4015811100ae027c7d780b502dd00ae134931502de0162008c01b00160b0476387570eda010c10f82651f7a01c400782c5013211bc015817102e605f40ea80e30a5a16d47ce8085006e0444010931504b206640088966806f07b41878481133226740d581388057006c00582c11d8e1d643c987531dc604f4021821f001e145c0d98f1b01c642e410b400f8086006c005800f0582087c76387531dc600dc042802b0a2e06cc78d80e3037a085a015c01b001e0944021821f08de097c01b808500160b0476387591e1600ac10e875b0f9a04f40b8817303aa14b4028811104f60c3c04e80c480a311bc09740378036003c00582c104a23b1c3ac8f0b00560874038803701be0d0a01bc01b001e002c1608043043e094476387591e1600ac10e87531dc63c6c2da8527067a06cc0ad8517009a05c422e8fa51e42097c5d9861514261644274855e805704f426290410ba2085c2e585ab010a0a4c2a5400f9f92002c00781f9006e0144005802f0086013412a87f30efe00ac5af81ee8057419489b814b098a00aa02fd2b509ee0eba028c0370502010c005814f08de097c130849f00a2017c0a58fd903de0adc15a861d23a5017e03987531dc6425c89140518016127c036813101fa01cc05187530e6e3b8c0ef91051ded00de028800b0086053c01b8f1b05fe00bc04282ef04c2127c038825f08de04bc08f92450ea63b8c8b08ee9050a05c415380bb04d60c8c02f4051801603f4051807102ca010c0a780371e360bfc017808505de014408f827b061e015c0f782850a4e0c1a028c00b0086053c01b8f1b05fe0bbc1cd4037801600640f8400f893e3b1c3a98ee32576003c01b808501e6022c0428ec70eae1db43a98ee3027a3f24021801b001601c404b809902860914028820b08d60be4187916d0902000c00081151331025e04280af1d8e1d4c771875b0f3e03e409e8043037a45b46df8161057e099c00182a705f204dc095837704f60c3c06e87ca81173b1c3a98edf1dc6002c050809701160cec15380f10f1206f40e240f39d8e1d4c7718043001601c478d84a109d605bc043816b00b2025a01bc00f008600dc78d84a1028613ac14d808702d6004c9408096806f00dc19840f18396089c1ab40979d8e1d64785804304063fc403a40379d8e1d6478587531dc6010c01b82251fe2025a01bcec70ea63b8c01b809782ee14041538dbf046500de007803708d6073c76387591e163f2400d8ff104160a149da838304de003404b40879e3620cc8a7816a80eb06fc78d81ca805b0ddc1ab400f9d8e1d4c7718fc9005a021c007818522c601d4774400f9d8e1d4c771849f0086003c05a80f30341021e0168fc90086006c0288ec70ea63b8c24f8043001601c41428323001e048c08781a122c63ba428b81cd054e05c412f80bb2206017e1c48013001a3a5a007d05903ca0a9c15b8ef71dd24b6401281ad02f206e4010800f003901460a1832d025900b676387570eda1d4c771813d093e010c005807103da00b404c8143030a00bc8b18ee90a2e4c8c0db82a702e2082c23780b50a661204042822327560c3c1bb89990f9606a409c402d83da3b1c3ad87cd027a3f24005807100be)))) (q (q (ReplayFast.packedGroup 6 0xb601a803f055a01940048085006e009c016814d069a48640df81512286048c8a18489052206c49334037807e0024148803705e200d44bc8761091200b417b83ce806f05448a1803f006a25e43b087990ed612240048085052200dc028834d027609d411e812080a300d44bc87610a2a05341e7403f8012021401a849f069e00b40a680270912082c28a835102a2171c77b876105220f3a004c035007e0ab40288fb3001203f400e92e7045500260ae8fb3007e006c24482a513aa1894004800d239e0f7c117802d05ee019403a82f7006a0d340e590e1026a017203ac035055a4b9c0df81cd21c2091c262876108ba11847db87dd037248dc26084570a8617443718b5880a33ecc00e81a3006a00fc05087d90ec23edc3c1801d0346028417b90831fe2072a01fc01d041601ec2ce8e57067100d600d800b05a600d40ea8fb3003600fc088800b05a6021402882c1006a07540a882e504a2330c10f823d029a0a44030c2750385014600d801d01c600fc088800b05a605f42cf814700a209442088275254e1e3c3c687c91dc60b246df405180360074071800b05a6469c028405984a6083410883090ba2396a028cb85043d00fe00d800b05a6008c01a81d5003a038c244914305460bac28a812702a202141608b8502fa167c10f808f04a23f9c1e7878e806b006c00e80e30306478c2ce821680670af4343401d804200cc2448035003a015c0308b6d00b2009c01f849f013611c48e782a71dee1d8c3a5807500a246f4181818480eb047c17f8efd03f10166010848900b201849ec85550ba20a44013849f0a763d241c5826d054e3bdc3b087dd09810186019802100b214ec030407188c210fa02bc033004200d402c853b00ae01860b4803d852212247c892990102003401e40578066008401a801d00b20214030814f023e469c0fc827500ad0186010848916da00d400e805900c2469c038812d03423b643b08fb7010a13142e5812a80e300848d38035003a0164042814700e209d4262807b0b560382038c0590042469c0198057817201640108033010a0c3c8d38291098a015a033ced90ec218d43e4938880c301640428123061e00842448b6d035a051c29984f30522131484680e10ba2130472d87db035635b202cc021093e0a447d9805900c215a40338025005e01c428d817321061e1c3b287d920fa06148d381ac80e301d40dc40679f66127c54d81bf00ea469c0dc81b71db21d847db87dd1f66050426284c10ba22d848cc81c480c300cc0a780fd1e3632f417f4059893e009c02c803300423ecc21580fc80bb0f3c3b0405980423ecc0a08021004e127c54d81c50b56016477b82a7239e004c83e91bd037101662448ee302110076010801b003a0a8c78c914300463f1c804805507860b847b7403d8656026a00ec0210066006c29d914302d20a8c78c80231f8e40240f2801f00aa04cc15a82e10232444400e8335007900d600d8033058200d410f8021091246f426281b3235e2db40ea40358042006c019853b00b2007e1489299003e469c01a405980363c6c0d9802f0932008400f829100b20bac84881d480b3006c01980210582469c12880850822044413a8291098a0c3c02bc42f147e0f545254051823e46f40d040218036002c169849f00660aa426280210e921d8402882bb004e405c23091af20b601640c6405180421d84028800b00ae046c015c5e120a1008600580570236131401982a90282006c7db876b0f061f7418e843d08860a7c22e85d100ba0aec78d82590042039c7a58f5901320a5c7ff402184b2008426284430ba210f422e918d0056079c0ce861a80bb117407f82d708c203bc0c680cb02ae20cc1848197032a0a3202bc4c50066002c154814100ae1d843b1876b0fba1d2c21e844308ba017400584c500ae1d843ee84430ba210f422e876b00660aa47db8783063a0a7c3cc81410a7601b40c6802f08c20aec03080e700e203240028087040208d40338099050a020a043c00b055209cc041c6310dc6470c13f4071816607dc39c4061803608e406581fd03fe030c147825f146e275c191866e80bb3c6c41982bb004a03bc02281fd0195015e262801b00160b4c24f80330552015c0c68f1b057646bc82d805981560a7a02bc03300a2002c00d82d3005e127c00582a90a762a6c28b8ee9053e05c4153912307f5014600d800b05a604348708ed90085011e2308027093e1d243b087e9008e4aec774817b0d1a03d415780b680870aec78d818c8067006c005802d05a600cc14f83ed031a00bc0218065021a0aec4bc84611349010e016800b00660a7c1f6818d05aa0b440d18569208a0aec23090b50fb60d943f24033801600b40198043208a0aea021c0330a36006c005802d05a6127c0138043050a028c09a90b5211e2aac3ed4043801603fc2dc845d08c2063426e907d002600e410383128067006c005802d00ca0aec021846100660632021c00b021a0144169403389ba1284016800b00360b4c0868065057643843b087dd0f061dac16b85b9098a028c09a90ad098242d406381710ba211740738863006500b602b8059093e00b40328143004e2d94021402d80ba006c2dc802d0122015c7e49291003616e401682db01220574212829903b207740c983231f3d017628d80571f9216e4262813500ba0214996845d00c2) (q (ReplayFast.packedGroup 6 0x140494019800a01a200bc00500c50056002801b01f60054031865f00d1005600291a70126013401580d7002a005c2e8843b00d20064042829b1772034c2d5804e8033001409e827b248a0c3c20a875b0eae1d643e6876d1e160edc26385cb0dc6075c069805b0c1d005e002802b01ae469c0498015027a005c03b8f35227e1d6c25e80d30f9a121403480191d362d7c37180b10109005e002802b01ae469c049827b010a2d7c82080d2802b001482280e880230014053400f828204a40e4400b800a034a004c1b11469001601080150016006c1698009001609fc002832704610016002800b0486003c15482d704b6002c0028243001e0aa457d8085061e00440c8848501fe0b5c036829f0146092400b81df03d61cdc0b386870ed21bd403e84c68023002c013802f0085003e005827f0032002c13f800f053e05cc0d180050486149c0088085082a0bd404280050016090c0f68165019e0c3c4ff8d0113cd0046002800b16be090a007c0050016090c296801101fe006c16b8479094e003c24280da8023068c002800b0486121400d8031010a004401b823102fa069c14281c704fe1054005823100360b4c13f8707010a07b41878039225a3e6c5ac403994ca07ec5154037890a2db2008c00b000a090c14f8325001609fc005823100360b4c24f8010806300140058243090a1c0413f803700620a7a01bc00b000a140412140318036002c169849f000a090c00882311e363a6c19f82ba802b00840028031002a07bc01c87610f0600f40c4803705b209047d9832106b100de0188005007a062401c87610ed600540f78037234e05ac24480851fba07245b680be807b00e43b1874b000a00c400a81ef006e469c0f1816a80730014018801503de00dc8d3816b004e0a7400d821d093e0b6416582cd048201b48d5905b0fae4ce40e48171054e08cc29984f31f66062c88180ef094202140ef8189000e029484685d11ebe011c23092f30fba0bea01bc031000a092c00d821d0cbe08ea00ac6d70522006c0028031043a07b41258065055a05ac11e80150392028c01b815d010a00e40608275147608a451a40378036001410e824b02d6091c22e9153001a09ac13784611f2e0ddc0c482c3040a1374890401580620014125806502d608f4148801b03da05447d99153010a00e400680c104ea0052018c489003600c401b829112d2454c0408f932532003404d826b1f2e0b0c1a385bb006a449480180cd00d63d5201ac5bb0522454c006896909121bfc01a93df1e1100de0f6816300720a4401b808502b2057c09380310912006c187803f03aa06dc13a8411007a019c0508b51037100fe0b18085061e07b401c8291006e05640af803102e600f401f842f017228a201fc01b068a066c8e78b5103be10640c2403d84ea104450e8f85147d00e68968f9b16c100de0b1808502b2057c09380310912006c16081f901fa0c3c1568275014648541158b5105fe0a4405c8066806300dc018903d053a0b147e481f104c200642da8fcf21d64232018d03d234e00c45af801b043e03bc10b803903da0214187813f082a045c0ea828700f23d844ff40398036049c0b18159010a07541878415022d00c600d803723d200c201bc16302b2122400d832b002e07ac9ec82c51f9240f48d386fb0dea153c2ab855909e600dc3438349066e041c919403782ce12ec26d84a68063021409f830f053a0b147e4903d091207b471c80811f26003401e828710ca449488183230aaa1c4417082e327b21a8450389ff0c86105450282670c0618142e48687150e0b72010c02100360014005929304860b5c16980ff090a127c1458031007200dc2f0863680730a2c2ee919e806f039414586fb0dea452c3438f55150e4bcc253403183ca0a2c24280ff05ae1c04952815300620a7c7aa803700723a6c2cc82a904623d8c13f40398b7613ba01bcf550a523d549518088806b19fc5bc40318bba2f12010c021000a002c08d810b021e047424385b516a20684018811f006a469c14e81230c66118487591ad02b2073201ac01b022204b432f812a8063042c087801b0016046c002811d16a206842da8191090e044481e815f206a46247c381230636132437a876308c21a1c3f592b721d62df2010c0190255007e07780c6803b0cd41a0803903e90026086865f04fd0016002800b04fe008400c4005800a1b5c00e8009014200d424f801f01fa42b43c387650062416c0a74031a34e001200fc0090142001401a801f039642b43c38765024a469c112401f800a469c5c2859f065e00267d98085003e0022016c1e500b1007e0028147234e00b400e801e805b00141418057044a14542cf84891e0d007e0028147170a122407793310c7204ec2e881ba80133ecc0428005003a08ac004836103e1002640c87df077a1302002c005003e04b401681f9003a082c0be8009010a00c48b68001056500c60a687650f26093c03d401f800a00b40fc801d04162e140a1801b0a76007a002c02d0012021400d8005006200d408f80ad003a04ea002c02d00120214002801d045601240f8400584ea00d400287710ed21e7c7718979000600da002c30f028e00d400287971dc625e40009186800b09d401f8005006d00fe1878411028e09d42448035019200dc00189790ec21f241db853d0a7e10d201bc56d1ea1) (ReplayFast.packedGroup 5 0x4d405180d504de27cc1bb8b3f063e07fc8174009803e005400b8011047a07b400784890c760e3c13a830f0012131483784c703be023200fc489053a001c048830b0f45001e2448006801f1224005800f207a001a007c00b09120054008802b000a18ec00b800f005e08f400f802d0b7600d495a900101d6021426484cb0dea09d41878291006608a40044035803e12240168005006900b600a81c0803f12240af8006801f00549c34007800200c2001c2b9051600ec22b400180060054005801101de00040038021012a04f463f8073004e1d6c3a987570f3e3b7c3b68469005a003c042827b061e04e40209146801f056c02f8950800f001c09f8129010a3ecc01e40078006002c00081ed002a0044077800702b23ecc0428079050e0c3c86d810706da27fc20a8018800f000c0058001002a0044077803d000e1e1476f876d0f1a4ca47ee84bd010a41e40578175036a169400c400780022edc0578007010a003c00a801120f212f47789328801f17445dc8052800f2edc05780a300de005400880ef1fba1dbc3f0823f004e1184014843f000e07cc0254001805e005400880ef000212f400f81130046003c042803d030e01bc05180371d3608fc371802708c200a47c087490ed61f243ee87392342077c1848043007e0ddc805403f876609cc01f40438612008c2088017052a00fe1738214806f00f40518085030e005400880ef015e066c5db81750f0a3b7c3b6878d234244f4208839f002e0a5402189d2803f12f400a801101de008409e8c7f00e6009c3a987591dbe1e4c00f8037007a028c82682ab015d00de1d78037010a02bc01f8018805b00f40cf80a3209a02ba00fc13d00e61d4c76f8015002231fc01384a3267602bc5db81a7007900060178015002203bc000800f007a4ca4825876f015e1d3411f8f81004d003e0118015217e471c14a809a800300bc00a801101de008409e80731b8e1d5c2e8874b0eda007c06580010612011411a828b041d000e0078015098a0044077800300423f446838c7f19e241043ab80af004e0c242e8874b20fa0094022823503fa49540174003802a004407781411f660214001802f00460a2403f802d0135000e00a801101de050418780031cb64efc00b400f807a003c023c0150021003e28d853b001e131408089930ba21dbc3b6875910323f442a486e316c20082001c30f027e09d411e80ef008e032c100876f00061d34022404781de1e743cf876f0e9e3dfc00080448087008c0f280d906ce041c1b88fc2807f16945c64005800a097201ec00503ad00e600280fa80630014074402f800a035a015c00501a1009e00280bc8043))) (q (ReplayFast.packedGroup 3 0xc47e887570fbe1d2c3a987e7028a125c0148ffb08c23bec7c0884d1fde01c400b8a0901da1a5436385e9047a4b8a001c0af004e011c00384a108d200240178317000500260108005006241f40128fd10eae1d2c262904101de003c6784007800e00e2002c009001a00842dc80a9002200ac002828506463fec026802708ba128426e907d003a081c00983128013006400b865f0011003e0fe8044801b001c004c01b0071001e003801f0c760024017802322860a8c02a40098522007c00b8015002208f40f6800f001200f40a88fb3010a05340304009803e005400b8011047a003c31d8009010a18940ae800d098a) (q (ReplayFast.packedGroup 1 0x6c0004003815e0c9c00c40018006002c0028031090a0002001c003000e167400c40078006145400384df0041000e0578003008e001c0108039000a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38526 : (runProg 6 (evenMask 217) (s38526,get4 s38526 0) p38526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h38 h56 h71 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38526 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z904 u2 2),Z5117,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u91 Z1592 91),(R Z6671 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,Z7438,Z2646,Z2646⟩⟩,⟨⟨(R Z297 u69 69),(R Z4020 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1123 85),Z5750,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1898 101),Z6833,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),(R Z7697 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4512,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6122 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2267 108),Z6986,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u118 Z3204 118)⟩,⟨⟨Z738,(R Z4788 u8 8),Z738,Z738⟩,⟨Z1476,(R Z6400 u128 128),Z1476,Z1476⟩,⟨Z2409,(R (R Z7146 u71 71) u104 104),Z2409,Z2409⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z947 27),Z5212,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1640,Z6725,Z1640,Z1640⟩,⟨(R (R u116 Z2699 116) u120 120),Z7481,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4116,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u118 Z1139 118),Z5985,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 Z1995 101),Z6876,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2977 121),(R Z7771 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4584,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1366 27),Z6236,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u37 Z2291 37),Z7029,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3271⟩,⟨⟨(R Z775 u71 71),(R Z4833 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1513,Z6485,Z1513,Z1513⟩,⟨Z2443,Z7302,Z2443,Z2443⟩,Z3508⟩⟩,⟨⟨⟨Z149,Z3805,Z149,Z149⟩,⟨(R Z1011 u52 52),Z5441,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),Z6767,(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,⟨(R u56 Z2810 56),Z7537,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u10 Z475 10),Z4224,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1189 85),(R Z6027 u128 128),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u10 Z2124 10),Z6920,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7836 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z684 10),Z4688,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1388 91),Z6301,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,(R Z7073 u71 71),Z2342,Z2342⟩,Z3327⟩,⟨⟨Z813,(R Z4888 u8 8),Z813,Z813⟩,⟨Z1531,Z6516,Z1531,Z1531⟩,⟨(R u57 Z2493 57),Z7347,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3589⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u116 Z1035 116),Z5601,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u34 Z1822 34),Z6794,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u56 Z2869 56),(R Z7642 u128 128),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4364,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1233,(R Z6070 u104 104),Z1233,Z1233⟩,⟨(R u108 Z2205 108),(R Z6945 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3155 u117 117)⟩,⟨⟨Z713,(R Z4756 u8 8),Z713,Z713⟩,⟨(R u27 Z1404 27),(R Z6346 u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R (R Z7110 u71 71) u104 104),Z2378,Z2378⟩,Z3384⟩,⟨⟨(R u1 Z833 1),Z5003,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1551,(R Z6606 u104 104),Z1551,Z1551⟩,⟨(R u118 (R u116 Z2580 116) 118),Z7400,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z909 u2 2),Z5138,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1606,(R Z6709 u128 128),Z1606,Z1606⟩,⟨(R u116 Z2681 116),(R Z7453 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4040 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1127 85),Z5851,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u118 (R u101 Z1941 101) 118),(R Z6848 u104 104),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨Z2946,(R Z7704 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨Z1307,(R (R Z6138 u71 71) u104 104),Z1307,Z1307⟩,⟨(R u108 Z2271 108),(R Z7001 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3233⟩,⟨⟨Z747,(R Z4803 u8 8),Z747,Z747⟩,⟨(R u85 Z1487 85),Z6452,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2424,(R Z7158 u71 71),Z2424,Z2424⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z967 91),Z5236,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,(R Z6732 u71 71),Z1653,Z1653⟩,⟨(R u118 Z2797 118),(R Z7504 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1154,Z5993,Z1154,Z1154⟩,⟨(R u56 Z2028 56),(R Z6886 u71 71),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2981 121),Z7785,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4616,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1374 27),Z6249,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2307 101),(R Z7054 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u56 Z3275 56)⟩,⟨⟨Z783,(R Z4842 u8 8),Z783,Z783⟩,⟨Z1518,(R Z6490 u128 128),Z1518,Z1518⟩,⟨Z2450,(R Z7312 u104 104),Z2450,Z2450⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3828,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1019 116),Z5454,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1786 u33 33),Z6773,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2819,(R Z7544 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4252,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1203,Z6041,Z1203,Z1203⟩,⟨(R u108 Z2144 108),Z6926,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u10 Z688 10),Z4708,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1392 91),Z6306,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),(R Z7080 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3352⟩,⟨⟨Z818,Z4906,Z818,Z818⟩,⟨Z1536,(R Z6531 u128 128),Z1536,Z1536⟩,⟨(R u121 Z2516 121),(R Z7362 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3599⟩⟩,⟨⟨⟨Z193,Z3881,Z193,Z193⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5616,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6801,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2918 57),Z7658,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u10 Z566 10),Z4428,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1241,Z6093,Z1241,Z1241⟩,⟨(R u108 Z2253 108),Z6953,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3174⟩,⟨⟨(R Z720 u74 74),(R Z4761 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1424 91),Z6357,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R (R Z7117 u71 71) u128 128),Z2382,Z2382⟩,Z3412⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5062,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1559 27),(R Z6610 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2606,Z7406,Z2606,Z2606⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z5158,Z932,Z932⟩,⟨Z1620,(R Z6713 u71 71),Z1620,Z1620⟩,⟨(R u116 Z2688 116),(R Z7460 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z393,Z4060,Z393,Z393⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5911,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1961 37),(R Z6855 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2951 57),(R (R Z7711 u104 104) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z642,Z4548,Z642,Z642⟩,⟨Z1329,(R Z6146 u71 71),Z1329,Z1329⟩,⟨(R u108 Z2275 108),(R Z7008 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z757,(R Z4812 u8 8),Z757,Z757⟩,⟨Z1501,(R Z6461 u104 104),Z1501,Z1501⟩,⟨Z2431,(R (R Z7166 u71 71) u128 128),Z2431,Z2431⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3776,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z982 91),Z5267,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1657 u128 128),(R Z6737 u71 71),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7513,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u10 Z460 10),Z4164,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1168,(R Z5998 u104 104),Z1168,Z1168⟩,⟨(R Z2086 u33 33),(R Z6892 u71 71),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7796 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4648,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1379 91),(R Z6262 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R (R Z7060 u71 71) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u56 Z3282 56)⟩,⟨⟨Z796,(R Z4852 u8 8),Z796,Z796⟩,⟨Z1523,(R Z6501 u104 104),Z1523,Z1523⟩,⟨(R Z2460 u44 44),Z7332,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3564⟩⟩,⟨⟨⟨Z173,Z3839,Z173,Z173⟩,⟨Z1027,Z5463,Z1027,Z1027⟩,⟨(R Z1791 u33 33),Z6781,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2852,Z7559,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z520 27),Z4292,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u56 Z1210 56),Z6047,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2181,Z6932,Z2181,Z2181⟩,(R u57 Z3116 57)⟩,⟨⟨Z699,(R Z4733 u8 8),Z699,Z699⟩,⟨(R u27 Z1396 27),(R Z6317 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,(R Z7086 u71 71),Z2367,Z2367⟩,Z3359⟩,⟨⟨Z822,Z4914,Z822,Z822⟩,⟨Z1541,(R Z6572 u104 104),Z1541,Z1541⟩,⟨Z2541,(R Z7372 u104 104),Z2541,Z2541⟩,Z3613⟩⟩,⟨⟨⟨Z247,(R Z3980 u8 8),Z247,Z247⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5656,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1879 37),Z6820,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),(R Z7665 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z577 10),Z4448,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R Z1251 u120 120),(R Z6098 u128 128),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2259 108),Z6971,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3181⟩,⟨⟨Z724,(R Z4769 u8 8),Z724,Z724⟩,⟨(R u91 Z1428 91),(R Z6370 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z7123 u71 71),Z2392,Z2392⟩,Z3418⟩,⟨⟨Z885,Z5072,Z885,Z885⟩,⟨(R u27 Z1570 27),(R Z6623 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2619 u52 52),Z7425,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z5177,Z936,Z936⟩,⟨Z1628,Z6719,Z1628,Z1628⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7467 u104 104) u128 128),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4084,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1135,Z5969,Z1135,Z1135⟩,⟨(R u37 Z1971 37),(R (R Z6862 u104 104) u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2973 121),Z7725,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z650,Z4564,Z650,Z650⟩,⟨(R Z1356 u74 74),(R (R Z6166 u71 71) u128 128),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2284 37),(R (R Z7015 u104 104) u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3265⟩,⟨⟨(R Z771 u71 71),(R Z4828 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1507,Z6469,Z1507,Z1507⟩,⟨Z2435,Z7296,Z2435,Z2435⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3786,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,Z5342,Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6743 u71 71),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u118 Z2805 118) u120 120),(R Z7521 u128 128),(R (R u118 Z2805 118) u120 120),(R (R u118 Z2805 118) u120 120)⟩⟩,⟨⟨(R u10 Z466 10),Z4188,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u85 Z1178 85),Z6021,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),(R Z6899 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7810 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,Z4668,Z680,Z680⟩,⟨(R u91 Z1383 91),Z6285,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R (R Z7067 u71 71) u128 128),Z2325,Z2325⟩,Z3319⟩,⟨⟨(R Z803 u8 8),(R Z4858 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1527,Z6509,Z1527,Z1527⟩,⟨(R u108 Z2468 108),Z7341,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3575⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨(R u116 Z1031 116),Z5493,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1815,Z6787,Z1815,Z1815⟩,⟨(R (R Z2856 u117 117) u120 120),(R Z7635 u104 104),(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4320,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u56 Z1219 56),Z6056,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2197 108),(R Z6938 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z706,(R Z4752 u8 8),Z706,Z706⟩,⟨(R u27 Z1400 27),Z6329,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R Z7093 u71 71),Z2374,Z2374⟩,Z3376⟩,⟨⟨Z827,Z4953,Z827,Z827⟩,⟨Z1546,(R Z6597 u128 128),Z1546,Z1546⟩,⟨(R u118 (R u116 Z2568 116) 118),Z7390,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩,Z3620⟩⟩,⟨⟨⟨Z287,(R Z4000 u8 8),Z287,Z287⟩,⟨Z1109,Z5732,Z1109,Z1109⟩,⟨(R u101 Z1890 101),Z6827,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2934 121),(R Z7677 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z596,Z4472,Z596,Z596⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6112 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2263 108),Z6977,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3194⟩,⟨⟨Z731,(R Z4774 u8 8),Z731,Z731⟩,⟨(R Z1469 u21 21),Z6381,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2404,(R Z7139 u71 71),Z2404,Z2404⟩,Z3434⟩,⟨⟨Z894,Z5092,Z894,Z894⟩,⟨(R u91 Z1585 91),(R (R Z6627 u104 104) u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2627 116),Z7432,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3692,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z906 u2 2),Z5120,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1596 91),Z6681,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2675 116),Z7439,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4024 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1124 85),Z5751,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6834,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u121 Z2941 121),Z7699,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4516,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6125 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2268 108),Z6987,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z739,(R Z4794 u8 8),Z739,Z739⟩,⟨(R u85 Z1481 85),Z6449,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2414,(R (R Z7147 u71 71) u104 104),Z2414,Z2414⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z953 27),Z5214,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1643,Z6726,Z1643,Z1643⟩,⟨(R u37 Z2712 37),(R Z7482 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4120,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u118 Z1140 118),Z5986,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z1996 101),(R Z6877 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2978 121),(R Z7774 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4588,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1368 27),Z6237,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2294 37),(R Z7030 u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u56 Z3272 56)⟩,⟨⟨Z777,(R Z4835 u8 8),Z777,Z777⟩,⟨Z1514,Z6486,Z1514,Z1514⟩,⟨Z2444,Z7305,Z2444,Z2444⟩,Z3509⟩⟩,⟨⟨⟨Z161,Z3809,Z161,Z161⟩,⟨(R Z1013 u52 52),Z5442,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6768,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u56 Z2811 56),(R Z7538 u128 128),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u10 Z478 10),Z4228,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1199 u71 71),(R Z6028 u128 128),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u34 Z2134 34),Z6921,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R Z3074 u52 52),(R Z7842 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z685,Z4692,Z685,Z685⟩,⟨(R u91 Z1389 91),Z6302,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),(R (R Z7074 u71 71) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3337⟩,⟨⟨Z814,(R Z4893 u8 8),Z814,Z814⟩,⟨Z1532,Z6525,Z1532,Z1532⟩,⟨(R u57 Z2497 57),Z7348,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3591⟩⟩,⟨⟨⟨Z190,Z3874,Z190,Z190⟩,⟨Z1036,Z5606,Z1036,Z1036⟩,⟨Z1825,Z6797,Z1825,Z1825⟩,⟨(R u56 Z2879 56),(R Z7652 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4384,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1235,(R Z6071 u104 104),Z1235,Z1235⟩,⟨Z2222,Z6947,Z2222,Z2222⟩,Z3158⟩,⟨⟨Z717,(R Z4757 u8 8),Z717,Z717⟩,⟨(R u91 Z1421 91),Z6353,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,(R Z7112 u71 71),Z2379,Z2379⟩,Z3385⟩,⟨⟨(R u65 Z859 65),Z5011,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1553,(R Z6607 u104 104),Z1553,Z1553⟩,⟨(R u116 Z2582 116),Z7402,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z5139,Z920,Z920⟩,⟨Z1610,(R Z6710 u128 128),Z1610,Z1610⟩,⟨(R u116 Z2682 116),Z7455,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4044 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5872,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1958,Z6850,Z1958,Z1958⟩,⟨(R u57 Z2948 57),(R Z7706 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,Z4532,Z621,Z621⟩,⟨Z1318,(R (R Z6139 u71 71) u104 104),Z1318,Z1318⟩,⟨(R u108 Z2272 108),Z7003,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3251⟩,⟨⟨Z751,(R Z4806 u8 8),Z751,Z751⟩,⟨(R u85 Z1493 85),Z6457,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2427,(R Z7161 u71 71),Z2427,Z2427⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),Z5246,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1654 u128 128),(R Z6733 u71 71),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u118 Z2798 118),Z7506,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1156,Z5994,Z1156,Z1156⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6887 u71 71),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2982 121),(R Z7786 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z673,Z4620,Z673,Z673⟩,⟨(R u27 Z1375 27),Z6252,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u101 Z2310 101),(R Z7056 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u56 Z3278 56)⟩,⟨⟨Z784,(R Z4844 u8 8),Z784,Z784⟩,⟨Z1520,(R Z6491 u128 128),Z1520,Z1520⟩,⟨Z2451,Z7315,Z2451,Z2451⟩,Z3543⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3830,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1021,Z5455,Z1021,Z1021⟩,⟨(R Z1787 u33 33),Z6774,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2821,(R (R Z7545 u104 104) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4256,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u56 Z1205 56),Z6043,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2155 108),Z6927,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u10 Z689 10),Z4724,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1393 91),Z6313,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),(R (R Z7081 u71 71) u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3353⟩,⟨⟨Z819,Z4908,Z819,Z819⟩,⟨Z1537,(R Z6532 u128 128),Z1537,Z1537⟩,⟨(R u121 Z2523 121),Z7365,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3602⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3883,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5637,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u108 Z1853 108),Z6804,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2925 57),(R Z7659 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4432,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1244,Z6095,Z1244,Z1244⟩,⟨(R u108 Z2254 108),Z6954,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3177⟩,⟨⟨Z721,(R Z4762 u8 8),Z721,Z721⟩,⟨(R u91 Z1425 91),Z6365,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2386,(R Z7119 u71 71),Z2386,Z2386⟩,Z3413⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5063,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1560 27),(R Z6612 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2615 u52 52),Z7409,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z5165,Z933,Z933⟩,⟨Z1621,Z6715,Z1621,Z1621⟩,⟨(R u116 Z2689 116),(R Z7462 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z396,Z4064,Z396,Z396⟩,⟨Z1132,(R Z5922 u104 104),Z1132,Z1132⟩,⟨(R u37 Z1962 37),(R Z6857 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2953 57),Z7718,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z643,Z4552,Z643,Z643⟩,⟨Z1351,(R Z6148 u71 71),Z1351,Z1351⟩,⟨Z2276,(R Z7010 u104 104),Z2276,Z2276⟩,(R Z3260 u128 128)⟩,⟨⟨Z760,(R Z4817 u8 8),Z760,Z760⟩,⟨Z1504,(R Z6462 u104 104),Z1504,Z1504⟩,⟨Z2432,(R (R Z7172 u71 71) u128 128),Z2432,Z2432⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3778,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z5297,Z985,Z985⟩,⟨(R Z1658 u128 128),(R Z6739 u71 71),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),(R Z7514 u104 104),(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u10 Z462 10),Z4168,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R Z1170 u21 21),(R Z6000 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2096 121),(R (R Z6893 u71 71) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7803 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4652,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1380 91),(R Z6263 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R Z7062 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3283⟩,⟨⟨(R Z798 u8 8),(R Z4853 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1524,(R Z6502 u104 104),Z1524,Z1524⟩,⟨(R Z2461 u44 44),Z7334,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3568⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,⟨(R u116 Z1028 116),Z5466,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1812,Z6782,Z1812,Z1812⟩,⟨(R (R Z2853 u117 117) u120 120),(R Z7560 u128 128),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4304,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1212,Z6048,Z1212,Z1212⟩,⟨(R Z2193 u44 44),Z6934,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3123 57)⟩,⟨⟨Z700,(R Z4738 u8 8),Z700,Z700⟩,⟨(R u27 Z1397 27),(R Z6318 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,(R (R Z7087 u71 71) u104 104),Z2368,Z2368⟩,Z3372⟩,⟨⟨Z823,Z4922,Z823,Z823⟩,⟨Z1542,Z6577,Z1542,Z1542⟩,⟨(R u34 Z2551 34),(R Z7375 u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z3984 u8 8),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1095,Z5710,Z1095,Z1095⟩,⟨(R u37 Z1881 37),(R Z6821 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2930 121),(R (R Z7666 u104 104) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4460,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R Z1252 u120 120),(R Z6099 u128 128),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2260 108),Z6973,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3183 u54 54)⟩,⟨⟨Z726,(R Z4771 u8 8),Z726,Z726⟩,⟨(R u91 Z1429 91),(R Z6371 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2395,(R Z7126 u71 71),Z2395,Z2395⟩,Z3420⟩,⟨⟨Z887,Z5073,Z887,Z887⟩,⟨(R u27 Z1571 27),(R Z6624 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2621 116),(R Z7426 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z938 27),Z5191,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1629,Z6720,Z1629,Z1629⟩,⟨(R (R u116 Z2696 116) u120 120),Z7474,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4088,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u118 Z1136 118),Z5973,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u37 Z1972 37),Z6869,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2974 121),(R Z7726 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z654,Z4568,Z654,Z654⟩,⟨(R Z1357 u74 74),(R (R Z6168 u71 71) u128 128),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2285 37),Z7022,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z772 u71 71),(R Z4829 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1509,Z6470,Z1509,Z1509⟩,⟨Z2437,Z7298,Z2437,Z2437⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,Z5418,Z1000,Z1000⟩,⟨(R u34 Z1726 34),(R Z6746 u71 71),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2806,(R Z7531 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z469 10),Z4212,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1181,Z6024,Z1181,Z1181⟩,⟨Z2112,(R (R Z6900 u71 71) u128 128),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7811 u104 104) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z681,Z4669,Z681,Z681⟩,⟨(R u91 Z1384 91),(R Z6289 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,(R Z7068 u71 71),Z2329,Z2329⟩,Z3321⟩,⟨⟨Z805,(R Z4861 u8 8),Z805,Z805⟩,⟨Z1528,Z6513,Z1528,Z1528⟩,⟨(R u108 Z2474 108),(R Z7342 u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3577⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨Z1032,Z5571,Z1032,Z1032⟩,⟨Z1817,Z6788,Z1817,Z1817⟩,⟨(R Z2858 u117 117),Z7637,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R u91 Z544 91),Z4328,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1222 u8 8),Z6066,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2198 108),Z6940,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z707,(R Z4753 u8 8),Z707,Z707⟩,⟨(R u27 Z1401 27),Z6341,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2375,(R (R Z7094 u71 71) u128 128),Z2375,Z2375⟩,Z3378⟩,⟨⟨Z828,Z4980,Z828,Z828⟩,⟨Z1547,(R Z6598 u128 128),Z1547,Z1547⟩,⟨(R u116 Z2571 116),(R Z7391 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3632⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4008 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1112,Z5735,Z1112,Z1112⟩,⟨(R u101 Z1891 101),(R Z6828 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2935 121),Z7680,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4476,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6113 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2264 108),Z6980,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u118 Z3201 118)⟩,⟨⟨Z732,(R Z4777 u8 8),Z732,Z732⟩,⟨Z1470,Z6393,Z1470,Z1470⟩,⟨Z2406,(R Z7140 u71 71),Z2406,Z2406⟩,Z3436⟩,⟨⟨Z896,Z5095,Z896,Z896⟩,⟨(R u91 Z1586 91),(R (R Z6628 u104 104) u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2630 116),(R Z7433 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z907 u2 2),Z5122,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u91 Z1597 91),(R Z6685 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2676 116),Z7442,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4028 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5752,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6837,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u121 Z2944 121),Z7700,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4520,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6126 u71 71),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2269 108),Z6990,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3211⟩,⟨⟨Z742,(R Z4800 u8 8),Z742,Z742⟩,⟨(R u85 Z1482 85),Z6450,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2418,(R (R Z7150 u71 71) u104 104),Z2418,Z2418⟩,Z3445⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨(R u27 Z954 27),Z5215,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z6729,Z1646,Z1646⟩,⟨(R u37 Z2714 37),(R Z7488 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4124,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u118 Z1141 118),Z5987,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1998 101),(R Z6883 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2979 121),(R (R Z7775 u104 104) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4596,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1369 27),Z6245,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2296 37),(R Z7036 u128 128),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u56 Z3273 56)⟩,⟨⟨Z778,(R Z4837 u8 8),Z778,Z778⟩,⟨Z1515,Z6488,Z1515,Z1515⟩,⟨Z2445,(R Z7306 u128 128),Z2445,Z2445⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3823,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z1014 u52 52),Z5443,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z6770,Z1765,Z1765⟩,⟨(R u56 Z2813 56),(R Z7540 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4244,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1201,(R Z6030 u71 71),Z1201,Z1201⟩,⟨(R u34 (R u10 Z2135 10) 34),Z6923,(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7848 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z686,Z4700,Z686,Z686⟩,⟨(R u91 Z1390 91),Z6303,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R Z7076 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3341⟩,⟨⟨Z815,(R Z4901 u8 8),Z815,Z815⟩,⟨Z1533,(R Z6529 u128 128),Z1533,Z1533⟩,⟨(R u57 Z2499 57),Z7351,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3593⟩⟩,⟨⟨⟨Z191,Z3875,Z191,Z191⟩,⟨(R u85 Z1070 85),Z5607,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u34 Z1831 34),(R Z6798 u104 104),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u56 (R (R Z2880 u52 52) u54 54) 56),Z7654,(R u56 (R (R Z2880 u52 52) u54 54) 56),(R u56 (R (R Z2880 u52 52) u54 54) 56)⟩⟩,⟨⟨Z560,Z4412,Z560,Z560⟩,⟨Z1238,(R Z6072 u104 104),Z1238,Z1238⟩,⟨(R u108 Z2250 108),Z6950,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3161⟩,⟨⟨(R Z718 u74 74),(R Z4758 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1422 91),Z6354,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,(R Z7113 u71 71),Z2380,Z2380⟩,Z3386⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5058,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1554 27),(R Z6608 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u118 Z2585 118),(R Z7403 u104 104),(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z5141,Z930,Z930⟩,⟨Z1617,(R Z6711 u128 128),Z1617,Z1617⟩,⟨(R u116 Z2683 116),Z7456,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z390,(R Z4048 u8 8),Z390,Z390⟩,⟨(R u85 Z1129 85),Z5890,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1959 37),Z6851,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2949 57),(R Z7707 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z639,Z4536,Z639,Z639⟩,⟨(R u10 Z1321 10),(R (R Z6140 u71 71) u104 104),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2273 108),Z7004,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3257⟩,⟨⟨Z753,(R Z4808 u8 8),Z753,Z753⟩,⟨Z1496,Z6458,Z1496,Z1496⟩,⟨Z2429,(R (R Z7162 u71 71) u128 128),Z2429,Z2429⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z5258,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1655 u128 128),(R Z6734 u71 71),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u118 Z2799 118),Z7507,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1158,Z5996,Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R Z6889 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2999,Z7789,Z2999,Z2999⟩⟩,⟨⟨Z674,Z4624,Z674,Z674⟩,⟨(R u27 Z1377 27),Z6260,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R Z7057 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u56 Z3279 56)⟩,⟨⟨Z787,(R Z4847 u8 8),Z787,Z787⟩,⟨Z1521,(R Z6492 u128 128),Z1521,Z1521⟩,⟨Z2455,Z7318,Z2455,Z2455⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3835,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u116 Z1022 116),Z5457,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1788 u33 33),Z6777,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2824,Z7555,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z515 27),Z4264,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1206,Z6045,Z1206,Z1206⟩,⟨(R (R Z2168 u74 74) u98 98),Z6930,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 Z690 10),Z4728,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1394,Z6315,Z1394,Z1394⟩,⟨Z2358,(R Z7083 u71 71),Z2358,Z2358⟩,Z3355⟩,⟨⟨Z820,Z4910,Z820,Z820⟩,⟨Z1539,(R Z6570 u104 104),Z1539,Z1539⟩,⟨(R u121 Z2529 121),(R Z7369 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3603⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3886,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5651,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u116 Z1854 116),(R Z6805 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2926 57),(R Z7661 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z570,Z4436,Z570,Z570⟩,⟨(R Z1249 u120 120),Z6096,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2255 108),Z6957,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3179 u54 54)⟩,⟨⟨(R Z722 u74 74),(R Z4765 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1426 91),Z6366,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R (R Z7120 u71 71) u104 104),Z2388,Z2388⟩,Z3415⟩,⟨⟨Z883,Z5065,Z883,Z883⟩,⟨(R u27 Z1564 27),(R Z6621 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2616 u52 52),(R Z7410 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z5171,Z934,Z934⟩,⟨Z1622,Z6716,Z1622,Z1622⟩,⟨(R u116 Z2693 116),(R Z7463 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4072,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1133,(R Z5959 u71 71),Z1133,Z1133⟩,⟨(R u37 Z1969 37),(R Z6858 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2954 57),Z7721,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z644,Z4556,Z644,Z644⟩,⟨(R Z1354 u74 74),(R Z6164 u71 71),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2278 37),(R Z7011 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3262 u128 128)⟩,⟨⟨Z763,(R Z4826 u8 8),Z763,Z763⟩,⟨Z1505,(R Z6463 u104 104),Z1505,Z1505⟩,⟨Z2433,Z7293,Z2433,Z2433⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5314,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6740 u71 71) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),Z7517,(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u10 Z463 10),Z4180,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1175 85),Z6005,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2100 121),(R Z6895 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7806 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4656,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1381 91),(R Z6264 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R Z7063 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u56 Z3284 56)⟩,⟨⟨(R Z799 u8 8),(R Z4856 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1525,(R Z6503 u104 104),Z1525,Z1525⟩,⟨(R u108 Z2462 108),(R Z7335 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3572⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨Z1029,Z5472,Z1029,Z1029⟩,⟨Z1813,Z6784,Z1813,Z1813⟩,⟨(R (R Z2854 u117 117) u120 120),(R Z7566 u128 128),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u27 Z524 27),Z4308,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u56 Z1214 56),Z6053,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2194 u44 44),Z6935,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z701,(R Z4741 u8 8),Z701,Z701⟩,⟨(R u27 Z1398 27),(R Z6320 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2369,(R Z7089 u71 71),Z2369,Z2369⟩,Z3373⟩,⟨⟨Z825,Z4924,Z825,Z825⟩,⟨Z1543,Z6581,Z1543,Z1543⟩,⟨(R u34 Z2561 34),(R (R Z7376 u104 104) u128 128),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R Z3988 u8 8),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1106,Z5718,Z1106,Z1106⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6823,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2931 121),Z7673,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z582,Z4464,Z582,Z582⟩,⟨(R Z1253 u120 120),(R Z6100 u128 128),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2261 108),(R Z6974 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u118 Z3192 118)⟩,⟨⟨Z728,(R Z4772 u8 8),Z728,Z728⟩,⟨(R u91 Z1430 91),(R Z6372 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,(R (R Z7127 u71 71) u128 128),Z2401,Z2401⟩,Z3432⟩,⟨⟨Z888,Z5089,Z888,Z888⟩,⟨(R u91 Z1580 91),(R (R Z6625 u104 104) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2623 116),Z7428,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3747,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z941 27),Z5209,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1634,Z6722,Z1634,Z1634⟩,⟨(R u116 Z2697 116),Z7477,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z405 u104 104),Z4100,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u118 Z1137 118),Z5981,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1973 37),Z6872,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2975 121),(R Z7732 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4572,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1358 u74 74),Z6233,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2287 37),Z7025,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u56 Z3269 56)⟩,⟨⟨Z773,(R Z4831 u8 8),Z773,Z773⟩,⟨Z1510,Z6474,Z1510,Z1510⟩,⟨Z2438,(R Z7299 u104 104),Z2438,Z2438⟩,Z3493⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3789,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1001,Z5431,Z1001,Z1001⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R Z6747 u71 71) u128 128),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨(R u56 Z2807 56),Z7533,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u10 Z471 10),Z4216,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1183,(R Z6025 u128 128),Z1183,Z1183⟩,⟨Z2117,Z6917,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7817 u104 104) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4672,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1385 91),Z6293,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2335,(R Z7070 u71 71),Z2335,Z2335⟩,Z3322⟩,⟨⟨Z811,(R Z4869 u8 8),Z811,Z811⟩,⟨Z1529,Z6514,Z1529,Z1529⟩,⟨(R (R Z2485 u104 104) u128 128),Z7344,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3578⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,⟨(R u116 Z1033 116),Z5598,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1818,Z6791,Z1818,Z1818⟩,⟨(R u56 Z2867 56),Z7638,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4348,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,Z6068,Z1229,Z1229⟩,⟨(R u108 Z2201 108),Z6941,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z711,(R Z4754 u8 8),Z711,Z711⟩,⟨(R u27 Z1402 27),Z6344,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,(R Z7107 u71 71),Z2376,Z2376⟩,Z3380⟩,⟨⟨Z829,Z4981,Z829,Z829⟩,⟨Z1548,(R Z6600 u128 128),Z1548,Z1548⟩,⟨(R u118 Z2574 118),(R Z7397 u128 128),(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3633⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4012 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5736,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u101 Z1894 101),Z6830,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2937 121),(R Z7681 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4504,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6114 u71 71),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2265 108),(R Z6981 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u118 Z3202 118)⟩,⟨⟨Z733,(R Z4782 u8 8),Z733,Z733⟩,⟨(R Z1473 u21 21),(R Z6397 u128 128),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2407,(R Z7143 u71 71),Z2407,Z2407⟩,Z3437⟩,⟨⟨Z898,Z5101,Z898,Z898⟩,⟨(R u91 Z1590 91),Z6653,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,Z7435,Z2632,Z2632⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3706,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R Z908 u2 2),Z5126,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u91 Z1598 91),(R Z6688 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2677 116),(R Z7443 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4032 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1126 85),Z5773,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1940 101),(R Z6838 u128 128),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2945 121),Z7703,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4524,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6128 u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2270 108),(R Z6991 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3219⟩,⟨⟨Z744,(R Z4802 u8 8),Z744,Z744⟩,⟨Z1483,Z6451,Z1483,Z1483⟩,⟨Z2420,(R (R (R Z7151 u71 71) u104 104) u128 128),Z2420,Z2420⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z964 91),Z5221,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,(R Z6730 u128 128),Z1649,Z1649⟩,⟨(R (R Z2722 u21 21) u54 54),Z7503,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1148,Z5988,Z1148,Z1148⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6885 u71 71),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2980 121),Z7782,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨(R u27 Z1372 27),Z6246,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2304 101),(R Z7053 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3274⟩,⟨⟨Z781,(R Z4838 u8 8),Z781,Z781⟩,⟨Z1517,(R Z6489 u128 128),Z1517,Z1517⟩,⟨Z2449,Z7311,Z2449,Z2449⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3826,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1018,Z5452,Z1018,Z1018⟩,⟨Z1773,(R Z6771 u104 104),Z1773,Z1773⟩,⟨(R u56 Z2815 56),(R Z7541 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4248,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1202,(R Z6032 u71 71),Z1202,Z1202⟩,⟨(R u34 (R u10 Z2137 10) 34),(R Z6924 u104 104),(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z687,Z4704,Z687,Z687⟩,⟨(R u91 Z1391 91),Z6305,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),(R Z7077 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3351⟩,⟨⟨Z817,(R Z4902 u8 8),Z817,Z817⟩,⟨Z1534,(R Z6530 u128 128),Z1534,Z1534⟩,⟨(R u57 Z2503 57),(R Z7352 u128 128),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3598⟩⟩,⟨⟨⟨Z192,Z3879,Z192,Z192⟩,⟨(R u85 Z1073 85),Z5610,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6800,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),Z7655,(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨Z565,Z4416,Z565,Z565⟩,⟨Z1239,Z6084,Z1239,Z1239⟩,⟨(R u108 Z2252 108),(R Z6951 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3168⟩,⟨⟨(R Z719 u74 74),(R Z4760 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1423 91),Z6355,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,(R Z7116 u71 71),Z2381,Z2381⟩,Z3390⟩,⟨⟨(R u65 Z866 65),Z5060,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),(R Z6609 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z7405,Z2594,Z2594⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z5147,Z931,Z931⟩,⟨Z1618,(R Z6712 u128 128),Z1618,Z1618⟩,⟨(R u116 Z2687 116),Z7459,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z391,Z4052,Z391,Z391⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5910,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1960 37),Z6854,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2950 57),(R Z7710 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z640,Z4544,Z640,Z640⟩,⟨(R u10 Z1324 10),(R Z6145 u71 71),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2274 108),Z7007,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z754,(R Z4810 u8 8),Z754,Z754⟩,⟨Z1500,Z6460,Z1500,Z1500⟩,⟨Z2430,(R Z7165 u71 71),Z2430,Z2430⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3775,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z5261,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1656 u128 128),(R Z6736 u71 71),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7510,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z455 u74 74),Z4156,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1167,(R Z5997 u104 104),Z1167,Z1167⟩,⟨(R u57 Z2076 57),(R Z6890 u71 71),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7790 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z675,Z4644,Z675,Z675⟩,⟨(R u91 Z1378 91),(R Z6261 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R Z7059 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u56 Z3281 56)⟩,⟨⟨Z790,(R Z4849 u8 8),Z790,Z790⟩,⟨Z1522,Z6497,Z1522,Z1522⟩,⟨(R Z2458 u44 44),(R Z7319 u128 128),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3550⟩⟩,⟨⟨⟨Z172,Z3837,Z172,Z172⟩,⟨(R u116 Z1025 116),Z5462,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1789 u33 33),(R Z6778 u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2850,(R Z7556 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z518 27),Z4272,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u56 Z1208 56),Z6046,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2170,(R Z6931 u128 128),Z2170,Z2170⟩,(R u57 Z3112 57)⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨(R u27 Z1395 27),Z6316,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2365,(R Z7084 u71 71),Z2365,Z2365⟩,Z3357⟩,⟨⟨Z821,Z4911,Z821,Z821⟩,⟨Z1540,(R Z6571 u104 104),Z1540,Z1540⟩,⟨(R Z2537 u117 117),(R Z7371 u104 104),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3604⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3976 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5652,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6818,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2927 57),(R Z7662 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4444,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1250 u120 120),(R Z6097 u128 128),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2257 108),(R Z6958 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z723 u74 74),(R Z4766 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1427 91),(R Z6369 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R Z7122 u71 71),Z2389,Z2389⟩,Z3417⟩,⟨⟨Z884,Z5066,Z884,Z884⟩,⟨(R u27 Z1565 27),(R Z6622 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2618 u52 52),Z7423,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z5175,Z935,Z935⟩,⟨Z1626,Z6717,Z1626,Z1626⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7466 u104 104),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4080,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u118 Z1134 118),Z5965,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1970 37),(R Z6861 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2955 57),(R Z7722 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z647,Z4560,Z647,Z647⟩,⟨Z1355,(R (R Z6165 u71 71) u128 128),Z1355,Z1355⟩,⟨(R u37 Z2281 37),(R Z7014 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3263⟩,⟨⟨Z766,(R Z4827 u8 8),Z766,Z766⟩,⟨Z1506,(R Z6464 u104 104),Z1506,Z1506⟩,⟨Z2434,Z7295,Z2434,Z2434⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5318,Z992,Z992⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6742 u71 71),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u118 (R Z2804 u117 117) 118),Z7520,(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨(R u10 Z465 10),Z4184,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u85 Z1176 85),Z6008,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2102 121),(R Z6896 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7807 u104 104) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z679,Z4664,Z679,Z679⟩,⟨(R u91 Z1382 91),Z6269,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R Z7066 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3317⟩,⟨⟨(R Z801 u8 8),(R Z4857 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1526,(R Z6504 u104 104),Z1526,Z1526⟩,⟨Z2465,Z7337,Z2465,Z2465⟩,Z3574⟩⟩,⟨⟨⟨Z180,Z3859,Z180,Z180⟩,⟨(R u116 Z1030 116),Z5487,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1814,(R Z6785 u104 104),Z1814,Z1814⟩,⟨(R (R Z2855 u117 117) u120 120),Z7634,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4312,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u56 Z1216 56),Z6054,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2195 u44 44),Z6937,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z705,(R Z4751 u8 8),Z705,Z705⟩,⟨(R u27 Z1399 27),Z6325,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,(R Z7090 u71 71),Z2371,Z2371⟩,Z3375⟩,⟨⟨Z826,Z4937,Z826,Z826⟩,⟨Z1544,Z6593,Z1544,Z1544⟩,⟨(R (R Z2563 u52 52) u54 54),(R Z7387 u128 128),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z3992 u8 8),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1107,Z5724,Z1107,Z1107⟩,⟨(R u101 Z1889 101),Z6824,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2932 121),Z7676,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4468,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1254,(R Z6110 u71 71),Z1254,Z1254⟩,⟨(R u108 Z2262 108),Z6976,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u118 Z3193 118)⟩,⟨⟨Z729,(R Z4773 u8 8),Z729,Z729⟩,⟨Z1447,Z6377,Z1447,Z1447⟩,⟨Z2403,(R (R Z7137 u71 71) u104 104),Z2403,Z2403⟩,Z3433⟩,⟨⟨Z892,Z5091,Z892,Z892⟩,⟨(R u91 Z1584 91),(R (R Z6626 u104 104) u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2626 116),Z7429,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z5211,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1635,(R Z6723 u104 104),Z1635,Z1635⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7478 u128 128),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,⟨Z1138,Z5982,Z1138,Z1138⟩,⟨(R u37 Z1974 37),(R Z6873 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2976 121),(R Z7770 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4580,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1362 27),Z6234,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2290 37),(R Z7026 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3270⟩,⟨⟨(R Z774 u71 71),(R Z4832 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1511,Z6475,Z1511,Z1511⟩,⟨Z2439,Z7301,Z2439,Z2439⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,⟨Z1003,Z5432,Z1003,Z1003⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),Z6764,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38)⟩,⟨(R u56 Z2808 56),Z7534,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u10 Z472 10),Z4220,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1187 85),(R Z6026 u128 128),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u34 Z2122 34),Z6918,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z3052,Z7835,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z683 10),Z4684,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1387 91),Z6296,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R Z7071 u71 71),Z2341,Z2341⟩,Z3323⟩,⟨⟨Z812,(R Z4887 u8 8),Z812,Z812⟩,⟨Z1530,Z6515,Z1530,Z1530⟩,⟨(R u57 Z2490 57),(R Z7345 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3579⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,⟨(R u116 Z1034 116),Z5599,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u34 Z1819 34),(R Z6792 u128 128),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u56 Z2868 56),Z7641,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4360,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,(R Z6069 u104 104),Z1232,Z1232⟩,⟨(R u108 Z2203 108),Z6944,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z712,(R Z4755 u8 8),Z712,Z712⟩,⟨(R u27 Z1403 27),(R Z6345 u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,(R Z7109 u71 71),Z2377,Z2377⟩,Z3382⟩,⟨⟨Z830,Z4990,Z830,Z830⟩,⟨Z1550,(R Z6605 u104 104),Z1550,Z1550⟩,⟨(R u118 (R u116 Z2578 116) 118),Z7399,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩,Z3635⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4016 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1122 85),Z5737,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1895 101),(R Z6831 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2939 121),(R Z7687 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,Z4508,Z608,Z608⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6121 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2266 108),(R Z6984 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3203⟩,⟨⟨Z735,(R Z4784 u8 8),Z735,Z735⟩,⟨(R u85 Z1475 85),(R Z6398 u128 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2408,(R (R Z7144 u71 71) u128 128),Z2408,Z2408⟩,Z3439⟩,⟨⟨Z901,Z5116,Z901,Z901⟩,⟨(R u91 Z1591 91),Z6665,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R Z7436 u104 104),Z2639,Z2639⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38526 ok38526)
