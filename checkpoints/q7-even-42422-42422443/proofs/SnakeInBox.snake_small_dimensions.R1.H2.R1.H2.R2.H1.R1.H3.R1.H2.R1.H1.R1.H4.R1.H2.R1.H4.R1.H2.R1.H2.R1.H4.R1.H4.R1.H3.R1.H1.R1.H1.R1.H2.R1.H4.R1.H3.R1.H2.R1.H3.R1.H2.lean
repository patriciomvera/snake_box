import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s33964 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 101166412513416) (lf 1080971125838446656) (lf 101166412513416) (lf 101166412513416)) (node (lf 13490512009) (lf 1026926279699988524) (lf 13490512009) (lf 13490512009)) (node (lf 9298226494919463764140) (lf 8191246156226359771144) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 774704907278172292) (lf 3506547) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124826914795126824) (lf 1080990367493259366) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 9445795892225754628108) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330428896601853558792) (lf 900827138058944536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 136354475212896) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 1112503466565697548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 8117459186528457113620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882915343) (lf 1144006673658003496) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 8855211866882985787432) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 1062963873282097232) (lf 17248821469) (lf 17248821469)) (node (lf 3326211) (lf 9445624781828193304636) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 892973) (lf 1117002671837872200) (lf 892973) (lf 892973)) (node (lf 1925339) (lf 9372062976718496792620) (lf 1925339) (lf 1925339)) (node (lf 925777) (lf 7674485122781442850828) (lf 925777) (lf 925777))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564863656) (lf 1144052856904466556) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134471) (lf 9372026963314640552008) (lf 14430134471) (lf 14430134471)) (node (lf 2040055) (lf 7305703364793423233038) (lf 2040055) (lf 2040055))) (node (node (lf 32437673631771) (lf 878288799225069596) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 8264916047727113371672) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 990873289868673044) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023841401) (lf 8191147086930162090010) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592731) (lf 963865987097739310) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788228421268288241712) (lf 1026922980896620584) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15839568098) (lf 7305541231908302716936) (lf 15839568098) (lf 15839568098)) (node (lf 3211535) (lf 8707854103567829532742) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 1144030862913814612) (lf 130304007577741) (lf 130304007577741)) (node (lf 647239) (lf 1080989266572345390) (lf 647239) (lf 647239)) (node (lf 141303419347121) (lf 7674539165976971395084) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 29139004497941) (lf 12483387450) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574676) (lf 138549740404776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101239497) (lf 1135043460841046136) (lf 15101239497) (lf 15101239497)) (node (lf 16980599003) (lf 9445624756539425865742) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069845) (lf 878300893987373086) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311901) (lf 8855193845887406506012) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664186958) (lf 846775148047990832) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926621089889) (lf 9445669799132769419290) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 123158188490904) (lf 125357413269556) (lf 123158188490904) (lf 123158188490904)) (node (lf 17248559281) (lf 1026943871617859624) (lf 17248559281) (lf 17248559281)) (node (lf 8121016393) (lf 5682263782215928414216) (lf 8121016393) (lf 8121016393)) (lf 3244315))) (node (node (node (lf 110512261111941) (lf 3211625) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015240155279) (lf 1080987065200279648) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271053890756686) (lf 8855337974269622157364) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056439) (lf 8707709956493916209164) (lf 2056439) (lf 2056439))) (node (node (lf 7822230218758660702340) (lf 16644137080) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1368215) (lf 105565196386356) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 891811141637423112) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768237) (lf 8707556838504631844884) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506572230797) (lf 810740301231980584) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 8265105201110486532124) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329681) (lf 999902479355985980) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224686273) (lf 8707755012281399296048) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503515811) (lf 1080971125435793466) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 9298275998224501112872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441600868396) (lf 9445426594857286320136) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 163831125229612) (lf 1135014321366990912) (lf 163831125229612) (lf 163831125229612)) (node (lf 22146662478) (lf 1026930677746565164) (lf 22146662478) (lf 22146662478)) (node (lf 8523669583) (lf 8191291192222633558024) (lf 8523669583) (lf 8523669583))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 1144040758518464614) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916693) (lf 9372026958916594040896) (lf 14295916693) (lf 14295916693)) (node (lf 16712114389) (lf 7674512145478718750734) (lf 16712114389) (lf 16712114389))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 16107995248) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 1112518859728715788) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089087) (lf 8191291198819703324692) (lf 2089087) (lf 2089087))) (node (node (lf 10671579287) (lf 963877534184423468) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 8264925063722461151272) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1112518865097424988) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 9445669817824467091516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (node (lf 4094042157) (lf 963886877818667092) (lf 4094042157) (lf 4094042157)) (node (lf 14832771277) (lf 8486367060699206123566) (lf 14832771277) (lf 14832771277)) (node (lf 7583965233) (lf 5682263784414951669772) (lf 7583965233) (lf 7583965233))) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 109961632350236) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 1117018066946818144) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 8707655914397899292686) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426501156891) (lf 878304192388087836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311931) (lf 7379562404179991855128) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 1153057304226037780) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023808625) (lf 7674692296060883664922) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15100797085) (lf 125357413220398) (lf 15100797085) (lf 15100797085)) (node (lf 11806492703664571351088) (lf 8855301938875533361192) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 9445795924111591833670) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355901063) (lf 3342685) (lf 13355901063) (lf 13355901063)) (node (lf 129754184654988) (lf 125358688460886) (lf 129754184654988) (lf 129754184654988)) (node (lf 647183) (lf 9371981913024715604014) (lf 647183) (lf 647183)) (node (lf 140753663525040) (lf 9445426597056309575692) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10182836931263069331474) (lf 13422911560) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123072213014) (lf 105564659515436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 9298240003512342544486) (lf 14295834777) (lf 14295834777)) (node (lf 17114816699) (lf 9445669792535699652622) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537050976269) (lf 954870333990141982) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 6862963500321660567580) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658223678075989245982) (lf 1112497971423395888) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 116061638510497148122693696) (lf 8707863086577828479002) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 19596148776) (lf 1116999922052169780) (lf 19596148776) (lf 19596148776)) (node (lf 1859779) (lf 9298167911833444024360) (lf 1859779) (lf 1859779)) (node (lf 8121098281) (lf 7674512142180183867400) (lf 8121098281) (lf 8121098281)) (lf 3359007))) (node (node (node (lf 900812293645844612) (lf 3244397) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 104465417232526) (lf 1135030260728823904) (lf 104465417232526) (lf 104465417232526)) (node (lf 132506252353737) (lf 9372026952319524274228) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 8191246158425383026700) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 17046790270) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 105565599039546) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 1062947927477813256) (lf 6376087579) (lf 6376087579)) (node (lf 139105067049149) (lf 7674638249566820237332) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832345237) (lf 864783496760524840) (lf 14832345237) (lf 14832345237)) (node (lf 139100905906333) (lf 9371954881531346681884) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088905808) (lf 1153024867290767420) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 9482770506747171700928) (lf 8707800048277673082928) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8486285992611741450374) (lf 1144021520219095098) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 8264925065921484406828) (lf 5436416071) (lf 5436416071)) (node (lf 139104396091627) (lf 8117360100739585015816) (lf 139104396091627) (lf 139104396091627)) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 19998916654) (lf 963880280748900424) (lf 19998916654) (lf 19998916654)) (node (lf 1925325) (lf 9371954890327439704108) (lf 1925325) (lf 1925325)) (node (lf 1648386740366983214) (lf 8707854069482969071624) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132503030833321) (lf 1135039060579942512) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416725) (lf 1035953272043389000) (lf 16443416725) (lf 16443416725)) (node (lf 16980549813) (lf 9445399576558056931342) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 1035935126880305176) (lf 12416393365) (lf 12416393365)) (node (lf 4094124059) (lf 136355548954736) (lf 4094124059) (lf 4094124059)) (node (lf 68725718556701) (lf 936847138313863182) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358985919) (lf 8707854076080038838292) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10671546511) (lf 125357413204012) (lf 10671546511) (lf 10671546511)) (node (lf 12819325087) (lf 9297942731852075089960) (lf 12819325087) (lf 12819325087)) (node (lf 17248821457) (lf 1153057309192093790) (lf 17248821457) (lf 17248821457)) (node (lf 3326217) (lf 8707863105269526151228) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 125358553784404) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832738445) (lf 8855337970971087274030) (lf 14832738445) (lf 14832738445)) (node (lf 70926084186193) (lf 7674512144379207122956) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (node (lf 4094074901) (lf 138548935098396) (lf 4094074901) (lf 4094074901)) (node (lf 16711868629) (lf 9298240000213807661152) (lf 16711868629) (lf 16711868629)) (node (lf 17249018041) (lf 8117414147233648443406) (lf 17249018041) (lf 17249018041))) (node (node (lf 6862900449933387776138) (lf 1008892087766876188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 6346391615862070296604) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701915) (lf 1112497969947000858) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023743041) (lf 9445579727140221845530) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15100780697) (lf 864790093830291508) (lf 15100780697) (lf 15100780697)) (node (lf 17248559295) (lf 8265042157312772997160) (lf 17248559295) (lf 17248559295)) (node (lf 135255434215622) (lf 6493893499862860808200) (lf 135255434215622) (lf 135255434215622)) (node (lf 3293461) (lf 8707863116264642429008) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 1135024763170685014) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 7896044232040197341236) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011597390000) (lf 8117360102938608271372) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515671) (lf 98967723868206) (lf 1515671) (lf 1515671)) (node (lf 16711950489) (lf 9372081028500401651824) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 8707863079980758712334) (lf 2072701) (lf 2072701))) (node (node (lf 10537361557) (lf 1080971123556745246) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472891) (lf 9297933718055750565916) (lf 139101174472891) (lf 139101174472891)) (node (lf 8265145767599913156766) (lf 1062947930162167856) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358969537) (lf 7674692308155511570480) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3154452519) (lf 1144021519816441908) (lf 3154452519) (lf 3154452519)) (node (lf 2654292) (lf 1117018063188721704) (lf 2654292) (lf 2654292)) (node (lf 13282196226605658472488) (lf 9445399573259522048008) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3227941))) (node (node (node (lf 1155211) (lf 3162479) (lf 1155211) (lf 1155211)) (node (lf 26941189365801) (lf 126459139612774) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080987069898670284) (lf 9298059835337991585850) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859763) (lf 8191291194421656813580) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 774702708119928856) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 136352327729216) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 806241099718197260) (lf 14832853203) (lf 14832853203)) (node (lf 141304224653533) (lf 9445525680646158417940) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386137229) (lf 1008913530189774888) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401632412) (lf 7379454321087469649950) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 999907980940656710) (lf 15101321437) (lf 15101321437)) (node (lf 9482761497348356702400) (lf 9445723854422925869104) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 401449) (lf 963875882702389312) (lf 401449) (lf 401449)) (node (lf 44535120453641) (lf 6862999537914772619308) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823917) (lf 7305757404690416893960) (lf 132507057823917) (lf 132507057823917)) (lf 3359031)))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 3288702989) (lf 125357748478024) (lf 3288702989) (lf 3288702989)) (node (lf 1925327) (lf 9371981911925203976236) (lf 1925327) (lf 1925327)) (node (lf 8657969261) (lf 9445795890026731372552) (lf 8657969261) (lf 8657969261))) (node (node (lf 9961593105864873598982) (lf 3539325) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8855301943827497320616) (lf 1135043458626453624) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12618104422856248672278) (lf 8855473093253559795784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 991351) (lf 8117261024846317568014) (lf 991351) (lf 991351))) (node (node (lf 12416393353) (lf 1134990678310223896) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221082) (lf 139654620758136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492372788973043740) (lf 1153057303823384590) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099733975230) (lf 6936768489915630878746) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966841503) (lf 1116999921515298860) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 1026919682361688104) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (node (lf 3260685) (lf 8191291226307494019142) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764917767) (lf 3490133) (lf 4764917767) (lf 4764917767)) (node (lf 7315234829) (lf 1117009265149542484) (lf 7315234829) (lf 7315234829)) (node (lf 6376005711) (lf 8486511175887282241582) (lf 6376005711) (lf 6376005711)) (node (lf 8657969201) (lf 9445399575458545303564) (lf 8657969201) (lf 8657969201))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163571348) (lf 98967321215016) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15101255833) (lf 1080990369707851878) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 7674737325460087685134) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618172539877081226) (lf 1144000076588236828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 6420223628153316507676) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 1112518860668239898) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 9445624763136495632410) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123155906789528) (lf 963869285632622644) (lf 123155906789528) (lf 123155906789528)) (node (lf 17248559293) (lf 9150485872852442087464) (lf 17248559293) (lf 17248559293)) (node (lf 1108012517094375590) (lf 8117206978352254140424) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490073) (lf 9445732885811436437596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152083657170950) (lf 3490145) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3154436111) (lf 125359359090784) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 7379562419573154644020) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056437) (lf 7305757406889440149516) (lf 2056437) (lf 2056437))) (node (node (lf 117110136348821) (lf 1867971) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466519) (lf 131953073193006) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 806222407751811080) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 68726792364093) (lf 6936669407425293664276) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86322065875085) (lf 1144001176099864606) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 7084387479601361141788) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371950412022486253726) (lf 1153057306105086000) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751857) (lf 9445579739234849751088) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11745435815) (lf 963872584167505978) (lf 11745435815) (lf 11745435815)) (node (lf 12027736546106405347334) (lf 9298194933431208296488) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 137454793089250) (lf 7674539163777948139528) (lf 137454793089250) (lf 137454793089250)) (lf 3195179))) (node (node (node (lf 17985404941) (lf 3285391) (lf 17985404941) (lf 17985404941)) (node (lf 62125695672361) (lf 138553767059580) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 8855337980866691924032) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 8707854071681992327180) (lf 8389599349) (lf 8389599349))) (node (node (lf 7895918115861830975622) (lf 878300893584719896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 15302459464) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 1112497969007476748) (lf 16846151899) (lf 16846151899)) (node (lf 139104664395965) (lf 8191201126827155750932) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414155484147122316) (lf 1080956278874701864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 7379472340983537303592) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1153057307581481030) (lf 141302345490641) (lf 141302345490641)) (node (lf 3252619) (lf 7674737350748855124028) (lf 3252619) (lf 3252619))) (node (node (lf 97318121824393) (lf 125357413367872) (lf 97318121824393) (lf 97318121824393)) (node (lf 598025) (lf 9297969755648862617644) (lf 598025) (lf 598025)) (node (lf 9298240007368016167116) (lf 8707709954294892953608) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359035))))) (node (node (node (node (node (lf 17314234374) (lf 3408193) (lf 17314234374) (lf 17314234374)) (node (lf 828759099802173576) (lf 1116998270033264704) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399305) (lf 9150449846254446313516) (lf 14027399305) (lf 14027399305)) (node (lf 9298240007367613317292) (lf 8707754990291166740488) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918820095354028164) (lf 3252619) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11216124835161333678124) (lf 1117019164512288870) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6241820693) (lf 1135032463308849216) (lf 6241820693) (lf 6241820693)) (node (lf 7852433461) (lf 6493920524759159963662) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261038683667218440) (lf 954870333587488792) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526441) (lf 138553498501216) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 999897532962947084) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8707754996888236507156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882882575) (lf 878300894926897196) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 9150359772062875484200) (lf 8523341871) (lf 8523341871)) (node (lf 1843421) (lf 1112518864292118608) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 8117504244514963456060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 1135017066589290568) (lf 4094009357) (lf 4094009357)) (node (lf 1794187) (lf 9372080991117006307372) (lf 1794187) (lf 1794187)) (node (lf 925745) (lf 8190993956846249820172) (lf 925745) (lf 925745))) (node (node (lf 927837190347636870) (lf 3178881) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 434227) (lf 85772107743256) (lf 434227) (lf 434227)) (node (lf 14967038151) (lf 8855446078252865290324) (lf 14967038151) (lf 14967038151)) (node (lf 2089207) (lf 7674638246268285353998) (lf 2089207) (lf 2089207))) (node (node (lf 50031738740763) (lf 774704907143184412) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026805) (lf 8855220865286147522584) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 1062947928283119636) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023841393) (lf 8707655920994969059354) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8191210140077751713934) (lf 1008901983371526190) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601592) (lf 8855274917277769089064) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16376439010) (lf 7674476113383164837896) (lf 16376439010) (lf 16376439010)) (node (lf 3244303) (lf 9445723866517553774662) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3195229) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 1144030866671910996) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 1117018063591374894) (lf 5302181903) (lf 5302181903)) (node (lf 132507057660081) (lf 8117261023746805940236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190542357) (lf 13087752250) (lf 46731190542357) (lf 46731190542357)) (node (lf 516153) (lf 139649252048936) (lf 516153) (lf 516153)) (node (lf 16711950549) (lf 1144050660095803512) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 8117504219226196017166) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025421) (lf 864777999202385950) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 9297915703657241051164) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 846773494955343920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926621089857) (lf 8191345245313766752282) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 3557138473) (lf 1035926879670681652) (lf 3557138473) (lf 3557138473)) (node (lf 9445602264933595545776) (lf 8486511172588747358248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121016361) (lf 6493920521460625080328) (lf 8121016361) (lf 8121016361)) (lf 3277083))) (node (node (node (lf 110512261243017) (lf 3309929) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 1080987068958376032) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271053890756680) (lf 9298059832039456702516) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023651) (lf 9445579719443640451084) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 16644595832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023591) (lf 109963242962996) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 936847137911209992) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768221) (lf 9445426601454356086804) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730843) (lf 878300894658461736) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 8855401011470265925660) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 1062952878165819452) (lf 70925010313297) (lf 70925010313297)) (node (lf 141303956250817) (lf 9445624775231123537968) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11745419399) (lf 1116999922454822970) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 9372080988917983051816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 200119438647340) (lf 6936768480020026228744) (lf 200119438647340) (lf 200119438647340)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 19998818348) (lf 1144019867797536832) (lf 19998818348) (lf 19998818348)) (node (lf 1695949) (lf 8265096202707324796972) (lf 1695949) (lf 1695949)) (node (lf 8523669551) (lf 8707800026287440527368) (lf 8523669551) (lf 8523669551))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 106114751783081) (lf 1117024658312331376) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 9298276011418640646208) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114357) (lf 8117234003248553295886) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893321) (lf 125354527252504) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 16644866168) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 806241099852414990) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658083935) (lf 8707800032884510294036) (lf 8658083935) (lf 8658083935))) (node (node (lf 10671579279) (lf 1008900883859898412) (lf 10671579279) (lf 10671579279)) (node (lf 12953575583) (lf 1026916383826755624) (lf 12953575583) (lf 12953575583)) (node (lf 17248821457) (lf 1153057309057876060) (lf 17248821457) (lf 17248821457)) (node (lf 3178761) (lf 8191345264005464424508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 81373256810629) (lf 3293515) (lf 81373256810629) (lf 81373256810629)) (node (lf 3288702989) (lf 963886881576763476) (lf 3288702989) (lf 3288702989)) (node (lf 15906513101) (lf 8855301942174068244526) (lf 15906513101) (lf 15906513101)) (node (lf 8657969261) (lf 6493920523659648335884) (lf 8657969261) (lf 8657969261))) (node (node (lf 1812111379) (lf 10470121500) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 1135032465456332896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 9445525677347623534606) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404369013426366930962) (lf 900805696709787676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064504365) (lf 8265042148516679974936) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976408625308) (lf 1112485875318915098) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023808609) (lf 8117414153830718210074) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12953313433) (lf 1080959577409585198) (lf 12953313433) (lf 12953313433)) (node (lf 12953575613) (lf 9150449844055423057960) (lf 12953575613) (lf 12953575613)) (node (lf 6913024071) (lf 9445363544462503018504) (lf 6913024071) (lf 6913024071)) (node (lf 3178773) (lf 8191345275000580702288) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3162463) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025420) (lf 1035945571368353878) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448519) (lf 9372026949020989390894) (lf 14027448519) (lf 14027448519)) (node (lf 132506990543024) (lf 6936768482219049484300) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10182981046451145187346) (lf 13423370312) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515699) (lf 15302230060) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 9372026979807314968678) (lf 16711852185) (lf 16711852185)) (node (lf 16846250171) (lf 8191345238716696985614) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 1008893187278503966) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714830349899919622172) (lf 7084324429206577840156) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862815) (lf 936847140595564592) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304359002353) (lf 9445732849527552720922) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 19596214316) (lf 1135006071473012788) (lf 19596214316) (lf 19596214316)) (node (lf 21743960136) (lf 9371954888128416448552) (lf 21743960136) (lf 21743960136)) (node (lf 7583899689) (lf 8117233999950018412552) (lf 7583899689) (lf 7583899689)) (lf 3490079))) (node (node (node (lf 7379454317793297612932) (lf 3260781) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 855780697969049742) (lf 1135030264486920288) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8855446076609906966728) (lf 8486367067296275890234) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056403) (lf 8707754992490189996044) (lf 2056403) (lf 2056403))) (node (node (lf 5838725143) (lf 17047249022) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 138550948364346) (lf 3825639465) (lf 3825639465)) (node (lf 6107586587) (lf 1153019920025387016) (lf 6107586587) (lf 6107586587)) (node (lf 141304224719085) (lf 8117360107336654782484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684861581) (lf 954855489308098600) (lf 12684861581) (lf 12684861581)) (node (lf 7084401006900703232156) (lf 9298239962830412316700) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321437) (lf 1153057306910392380) (lf 15101321437) (lf 15101321437)) (node (lf 9482770506747171569856) (lf 9445669811227397324848) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1384489) (lf 900825487919087680) (lf 1384489) (lf 1384489)) (node (lf 598087) (lf 1026916384095191084) (lf 598087) (lf 598087)) (node (lf 132507057873069) (lf 8191147077034557440008) (lf 132507057873069) (lf 132507057873069)) (lf 3375413)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 963880284506996808) (lf 1417261) (lf 1417261)) (node (lf 1679499) (lf 1035953270164340780) (lf 1679499) (lf 1679499)) (node (lf 13503584177087937364014) (lf 9445723832432693313544) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 1216014782356905990) (lf 3219847) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 132504104607917) (lf 1144046256076603504) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206549) (lf 1080989268317175880) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 6493947546356924235790) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253525) (lf 1080947482781679640) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550665754) (lf 138554572243056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 1112503466699915278) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358756543) (lf 9445723839029763080212) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966579351) (lf 1035935128222482476) (lf 14966579351) (lf 14966579351)) (node (lf 17114325179) (lf 9371729708147047514152) (lf 17114325179) (lf 17114325179)) (node (lf 23757373539) (lf 1153051258992459884) (lf 23757373539) (lf 23757373539)) (node (lf 3178765) (lf 9445732868219250393148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 125358554243156) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 1026937274950647854) (lf 15906480269) (lf 15906480269)) (node (lf 70926084186161) (lf 8117234002149041668108) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161191059) (lf 11275427880) (lf 14161191059) (lf 14161191059)) (node (lf 7852171285) (lf 139648446742556) (lf 7852171285) (lf 7852171285)) (node (lf 14430150809) (lf 9372026976508780085344) (lf 14430150809) (lf 14430150809)) (node (lf 1153058410315284664) (lf 8191201123528620867598) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043492070650799079562) (lf 125357413072924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860077) (lf 7895918118056491204636) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034719) (lf 936847139119169562) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023611969) (lf 7674737332057157451802) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15101075613) (lf 900818890849321012) (lf 15101075613) (lf 15101075613)) (node (lf 12953559225) (lf 1026930677478129704) (lf 12953559225) (lf 12953559225)) (node (lf 135255434215590) (lf 6936615357632695353352) (lf 135255434215590) (lf 135255434215590)) (node (lf 3375385) (lf 9445732879214366670928) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1188972293469052934) (lf 3342687) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288719375) (lf 1135024766928781398) (lf 3288719375) (lf 3288719375)) (node (lf 13893165199) (lf 8264979113515059462196) (lf 13893165199) (lf 13893165199)) (node (lf 1007733) (lf 8191147079233580695564) (lf 1007733) (lf 1007733))) (node (node (lf 117108525703317) (lf 15033524320) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023609) (lf 109962840309806) (lf 2023609) (lf 2023609)) (node (lf 16711753881) (lf 9372081032898448162936) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492573) (lf 9445732842930482954254) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361549) (lf 1116979578335592478) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021045) (lf 6641611578635998052380) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194654) (lf 1153018270220443696) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358904033) (lf 8117414165925346115632) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6912548903) (lf 900822189384204346) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 1144039660952993832) (lf 1630279) (lf 1630279)) (node (lf 1621361844067827752) (lf 6493947543058389352456) (lf 1621361844067827752) (lf 1621361844067827752)) (lf 3309861))) (node (node (node (lf 1171595) (lf 3211631) (lf 1171595) (lf 1171595)) (node (lf 35737416622121) (lf 131956697292912) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898670280) (lf 9298122885732774887482) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1728691) (lf 8707800028486463782924) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 878296495538143256) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 138551351017536) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 846775145632071692) (lf 16846135515) (lf 16846135515)) (node (lf 141304224653501) (lf 7305757411287486660628) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572181645) (lf 125355600994344) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808193998979228) (lf 8855193846986918133790) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321425) (lf 1062958375723958342) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 8707863098672456384560) (lf 3162371) (lf 3162371))) (node (node (lf 466985) (lf 1008911878976176192) (lf 466985) (lf 466985)) (node (lf 4899528713) (lf 7084360466799689891884) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091597) (lf 7674692286165279014920) (lf 139104396091597) (lf 139104396091597)) (lf 3408183)))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 7315267629) (lf 125357748936776) (lf 7315267629) (lf 7315267629)) (node (lf 1695883) (lf 9298239971626505338924) (lf 1695883) (lf 1695883)) (node (lf 7584194641) (lf 5460875833932270125068) (lf 7584194641) (lf 7584194641))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080961229026328744) (lf 1144050654123114616) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104419007622332438) (lf 9150620998433449492552) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040503) (lf 8707556835206096961550) (lf 1040503) (lf 1040503))) (node (node (lf 1253513) (lf 1135014318682636312) (lf 1253513) (lf 1253513)) (node (lf 1126004373065261234) (lf 139654889193596) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890977949) (lf 1112485874916261908) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153061708849987774) (lf 7305703371390492999706) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 87421577519247) (lf 1135001673426501676) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 8855247895680004816936) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 5682227753418909384712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293453) (lf 8707800060372300988486) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 1117009268907638868) (lf 59927477723149) (lf 59927477723149)) (node (lf 663631) (lf 8855446057362144362542) (lf 663631) (lf 663631)) (node (lf 7583965233) (lf 6493947545257412608012) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220629) (lf 11678081070) (lf 1220629) (lf 1220629)) (node (lf 1098981675520925874) (lf 15302197288) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868617) (lf 1117019166726881382) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 8117459183229922230286) (lf 8523833403) (lf 8523833403))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 7822176177757792567324) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232909938719) (lf 1153019921233346586) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889525345) (lf 8117504225823265783834) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1008911880251736216) (lf 1008905281906409524) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953526449) (lf 8265096200508301541416) (lf 12953526449) (lf 12953526449)) (node (lf 8121098343) (lf 8190993954647226564616) (lf 8121098343) (lf 8121098343)) (node (lf 3522841) (lf 9445795936206219739228) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188989886728962057) (lf 3514795) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 516143) (lf 125359359549536) (lf 516143) (lf 516143)) (node (lf 12396716473473078771784) (lf 7896071253637961613364) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007267) (lf 7674692288364302270476) (lf 2007267) (lf 2007267))) (node (node (lf 6641530511650192507012) (lf 15436636262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564839) (lf 136351119769646) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 666607519627640840) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658288700) (lf 7305604288900155785236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 1144021518340046878) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138605) (lf 8265006121918684200988) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 936852088599216188) (lf 1843297) (lf 1843297)) (node (lf 141304224751841) (lf 7674737344151785357360) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11342766215) (lf 1008908580441292858) (lf 11342766215) (lf 11342766215)) (node (lf 127008023060679) (lf 9150666016837537234984) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 8117261021547782684680) (lf 1941613) (lf 1941613)) (lf 3244331))) (node (node (node (lf 17985536013) (lf 3309935) (lf 17985536013) (lf 17985536013)) (node (lf 62126769446957) (lf 138553767518332) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 1026943873228472384) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 9445723834631716569100) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 131954818023496) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 936825693676134412) (lf 14967070875) (lf 14967070875)) (node (lf 139104127525053) (lf 8707709960891962720276) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1302559) (lf 1080971124227833896) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 8264916056523206393896) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 1112510068198965328) (lf 15101321425) (lf 15101321425)) (node (lf 3260675) (lf 8117459208518689669180) (lf 3260675) (lf 3260675))) (node (node (lf 101716705222793) (lf 1035933476740448320) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436416009) (lf 7084387488397454164012) (lf 5436416009) (lf 5436416009)) (node (lf 9298240007368016167084) (lf 9445579717244617195528) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506491))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 101166882300040) (lf 1116999922857476160) (lf 101166882300040) (lf 101166882300040)) (node (lf 114362699792520) (lf 9298023798844391161900) (lf 114362699792520) (lf 114362699792520)) (node (lf 8523751527) (lf 9445624753240890982408) (lf 8523751527) (lf 8523751527))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124835161333661736) (lf 1135033559263707238) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12544308438262509879316) (lf 9150666030031676768320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980582645) (lf 6936642382528994508814) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261038683667202056) (lf 963853892469833752) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16711688377) (lf 139653010145376) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 1112511163147206668) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 9445624759837960749076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399830) (lf 878304193461829676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 9297933724652820332584) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 1153035865829670992) (lf 141302345474257) (lf 141302345474257)) (node (lf 3514795) (lf 8191291220809935880252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 7315365933) (lf 1135017070347386952) (lf 7315365933) (lf 7315365933)) (node (lf 1925259) (lf 7084387489496965791790) (lf 1925259) (lf 1925259)) (node (lf 8657969233) (lf 8707502790911056789516) (lf 8657969233) (lf 8657969233))) (node (node (lf 927837191354310794) (lf 3211649) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 483379) (lf 109961363914776) (lf 483379) (lf 483379)) (node (lf 14967038103) (lf 8855473099850629562452) (lf 14967038103) (lf 14967038103)) (node (lf 2023655) (lf 8117360104038119899150) (lf 2023655) (lf 2023655))) (node (node (lf 10404224882845128286226) (lf 878296495806578716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026797) (lf 6862999526919656341528) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 1112518860265586708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841377) (lf 9445525683944693301274) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10671595673) (lf 1008913530592428078) (lf 10671595673) (lf 10671595673)) (node (lf 11806492703664705601584) (lf 9297996775047603634216) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 134156258156770) (lf 8117197971152999383048) (lf 134156258156770) (lf 134156258156770)) (node (lf 3260687) (lf 8707863110767084290118) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 11208351879) (lf 11208351879)) (node (lf 103365905588364) (lf 1008923973604081750) (lf 103365905588364) (lf 103365905588364)) (node (lf 778319) (lf 8855473078959908634670) (lf 778319) (lf 778319)) (node (lf 141303419117745) (lf 8191048000041778364428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801155093) (lf 12886040640) (lf 46732801155093) (lf 46732801155093)) (node (lf 466967) (lf 98967589650476) (lf 466967) (lf 466967)) (node (lf 15101239449) (lf 1144052859119059068) (lf 15101239449) (lf 15101239449)) (node (lf 17114816747) (lf 8191291195521168441358) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237069837) (lf 900806796221415454) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 6420241642551826022428) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 1112492473865175088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926620958785) (lf 8707854079378573721626) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 160532187676712) (lf 1080962875944468532) (lf 160532187676712) (lf 160532187676712)) (node (lf 1630403) (lf 8855446054063609479208) (lf 1630403) (lf 1630403)) (node (lf 6912811049) (lf 6936642379230459625480) (lf 6912811049) (lf 6912811049)) (lf 3293467))) (node (node (node (lf 756688309476966532) (lf 3178861) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 104465417232550) (lf 1117015862219309152) (lf 104465417232550) (lf 104465417232550)) (node (lf 123709085556937) (lf 1080989266974998580) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 7674737324360576057356) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309060) (lf 16912572540) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361316282518) (lf 131953475846196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087635) (lf 990890333439754248) (lf 6376087635) (lf 6376087635)) (node (lf 141304224768189) (lf 6936768486617095995412) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10537312397) (lf 837761898996252712) (lf 10537312397) (lf 10537312397)) (node (lf 139100905971885) (lf 9371909845535072895004) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585337444088922204) (lf 1153024867290284083) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141303419248833) (lf 8117504237917893689392) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503581351) (lf 1135009370007896122) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 6862972516317008347180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868396) (lf 7305703361494888349704) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 163831125229612) (lf 954873081494143048) (lf 163831125229612) (lf 163831125229612)) (node (lf 1679555) (lf 9298113870836938735660) (lf 1679555) (lf 1679555)) (node (lf 1648386740367179854) (lf 9445669789237164769288) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 25840603750407) (lf 3506553) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030849705) (lf 1117024662070427760) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482325) (lf 9372062987713613070400) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 8191020979543525720078) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253527) (lf 125357413040152) (lf 1253527) (lf 1253527)) (node (lf 9150449853405299277976) (lf 131956831289446) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555767837) (lf 1112485874513608718) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138711704186634616894) (lf 9445669795834234535956) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12819095707) (lf 1008913530458210348) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 8855220874082240544808) (lf 17114341567) (lf 17114341567)) (node (lf 1843409) (lf 1112518865231642718) (lf 1843409) (lf 1843409)) (node (lf 3211529) (lf 8707854098070271393852) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 1008922874092453972) (lf 7315267629) (lf 7315267629)) (node (lf 14027432077) (lf 1026930677880782894) (lf 14027432077) (lf 14027432077)) (node (lf 7584194641) (lf 6936642381429482881036) (lf 7584194641) (lf 7584194641))) (node (node (lf 1812127763) (lf 13087506460) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 131951865233436) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 8855473106447699329120) (lf 15101255893) (lf 15101255893)) (node (lf 17249018101) (lf 7305757407988951777294) (lf 17249018101) (lf 17249018101))) (node (node (lf 102815008792731) (lf 954870333855924252) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 8855337958876459368472) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 846775146571595802) (lf 1826911) (lf 1826911)) (node (lf 70927023808577) (lf 8191201130125690634266) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15101075615) (lf 1080971124630487086) (lf 15101075615) (lf 15101075615)) (node (lf 12953575601) (lf 9371810772940340330536) (lf 12953575601) (lf 12953575601)) (node (lf 843847) (lf 5460875831733246869512) (lf 843847) (lf 843847)) (node (lf 3227925) (lf 8707854109065387671632) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (node (lf 129754989961356) (lf 1080981571400237142) (lf 129754989961356) (lf 129754989961356)) (node (lf 14966989007) (lf 7084387492795500675124) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011597390000) (lf 7305703363693911605260) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10182981059645553156114) (lf 14228217940) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1564857) (lf 131952938975276) (lf 1564857) (lf 1564857)) (node (lf 16711950537) (lf 9298276037806919712880) (lf 16711950537) (lf 16711950537)) (node (lf 16846119099) (lf 8707854072781503954958) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 125357413089310) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187765) (lf 1026915283509805084) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 1112503468981616688) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002305) (lf 9445795899922336022554) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 160532187676712) (lf 1135014320561684532) (lf 160532187676712) (lf 160532187676712)) (node (lf 21743960136) (lf 1035953269895905320) (lf 21743960136) (lf 21743960136)) (node (lf 8120770601) (lf 8191020976244990836744) (lf 8120770601) (lf 8120770601)) (lf 3178789))) (node (node (node (lf 900812294652502150) (lf 3309933) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 104465350049934) (lf 1144037459983581280) (lf 104465350049934) (lf 104465350049934)) (node (lf 1008921229322191048) (lf 9371810782835944980538) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 9445624755439914237964) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 878287699444989976) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 15302393920) (lf 3825639449) (lf 3825639449)) (node (lf 8255135771) (lf 1153057303420731400) (lf 8255135771) (lf 8255135771)) (node (lf 141304224719069) (lf 8191147083631627206676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345229) (lf 954870334661230632) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401697964) (lf 9372026939125384740892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025212113) (lf 936857586157355078) (lf 123710025212113) (lf 123710025212113)) (node (lf 9482770506746634698944) (lf 8191345257408394657840) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 335911) (lf 900827140743299136) (lf 335911) (lf 335911)) (node (lf 4899528713) (lf 8486285994806401679404) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639725) (lf 8707655911099364409352) (lf 139104127639725) (lf 139104127639725)) (lf 3391797)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 401453) (lf 1008916277022687304) (lf 401453) (lf 401453)) (node (lf 1695939) (lf 1117018063457157164) (lf 1695939) (lf 1695939)) (node (lf 1974385) (lf 8707863076682223829000) (lf 1974385) (lf 1974385))) (node (node (lf 1216014783430647814) (lf 3391869) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132504104607913) (lf 1144046259834699888) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098999269653364884) (lf 1117018065336205384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547829) (lf 6936669404126758780942) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 1080971123154092056) (lf 101715094446217) (lf 101715094446217)) (node (lf 105016045559963) (lf 139654083887216) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669852) (lf 1062947927880466446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153061709118619870) (lf 8707863083279293595668) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12819095695) (lf 1080958477897957420) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 6862999535715749363752) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 1153057310131617900) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 9445795918614033694780) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3342673) (lf 2617368583) (lf 2617368583)) (node (lf 4094009357) (lf 1035944471856726100) (lf 4094009357) (lf 4094009357)) (node (lf 1695823) (lf 8486466139891008454702) (lf 1695823) (lf 1695823)) (node (lf 62129722499121) (lf 8191020978444014092300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403111059) (lf 13087604776) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 94569274638376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255881) (lf 9372063005305799114848) (lf 15101255881) (lf 15101255881)) (node (lf 2056315) (lf 8707709957593427836942) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539944263818) (lf 1080949681804935196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860061) (lf 8264852999531353325596) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 1112503467505221658) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590897) (lf 8117459189826991996954) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15101075609) (lf 900827139937992756) (lf 15101075609) (lf 15101075609)) (node (lf 12953559217) (lf 8486403086197690269736) (lf 12953559217) (lf 12953559217)) (node (lf 1108012517094375590) (lf 7305550239107557474312) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408153) (lf 9445795929609149972560) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188989885655097350) (lf 3375457) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 401455) (lf 1144031962425442390) (lf 401455) (lf 401455)) (node (lf 14966972559) (lf 8486340042399976734772) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 8707655913298387664908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 123156980039726) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 806221308240166920) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889492541) (lf 9445795893325266255886) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861595) (lf 1116999920575774750) (lf 12684861595) (lf 12684861595)) (node (lf 103916399599773) (lf 6862999529118679597084) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161129118) (lf 1153019922709741616) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358904001) (lf 8191201142220318539824) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6912598055) (lf 900827140340645946) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 8855473075661373751336) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726115) (lf 6936669400828223897608) (lf 15906726115) (lf 15906726115)) (lf 3326245))) (node (node (node (lf 1269899) (lf 3244399) (lf 1269899) (lf 1269899)) (node (lf 62125695688745) (lf 131956697751664) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898653896) (lf 9298194943326812946490) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056518695862450) (lf 9445669791436188024844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 878297595049787416) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 139650862661696) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 1112492471449255948) (lf 14832853147) (lf 14832853147)) (node (lf 141304224522429) (lf 7674692292762348781588) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730837) (lf 125357413171240) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592315) (lf 6420241649148895789096) (lf 4362592315) (lf 4362592315)) (node (lf 17248821471) (lf 1112518863621029958) (lf 17248821471) (lf 17248821471)) (node (lf 3195139) (lf 9445732861622180626480) (lf 3195139) (lf 3195139))) (node (node (lf 335881) (lf 1008913531800387648) (lf 335881) (lf 335881)) (node (lf 663625) (lf 7822230229749414133804) (lf 663625) (lf 663625)) (node (lf 139104396091565) (lf 8117414143935113560072) (lf 139104396091565) (lf 139104396091565)) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 499757) (lf 1035937874786959432) (lf 499757) (lf 499757)) (node (lf 1794243) (lf 9372026947921477763116) (lf 1794243) (lf 1794243)) (node (lf 7584194609) (lf 6493893502061884063756) (lf 7584194609) (lf 7584194609))) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 1080969475564880044) (lf 1144050657881211000) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856248573974) (lf 9150666034429723279432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974951) (lf 9445426598155821203470) (lf 974951) (lf 974951))) (node (node (lf 1515673) (lf 1143997877564981272) (lf 1515673) (lf 1515673)) (node (lf 9224227824150620029082) (lf 9371648634557661675544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 936847138716516372) (lf 139103053766813) (lf 139103053766813)) (node (lf 1148555360443547838) (lf 7674638252865355120666) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 105014032031887) (lf 1144008872681259052) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862567473) (lf 9297969753449839362088) (lf 70922862567473) (lf 70922862567473)) (node (lf 134156258156770) (lf 6493884492663606050824) (lf 134156258156770) (lf 134156258156770)) (node (lf 3326221) (lf 9445669823322025230406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 1135023663659057236) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465167) (lf 9371954891426951331886) (lf 5436465167) (lf 5436465167)) (node (lf 70926083956785) (lf 6936669403027247153164) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 29138736029715) (lf 13087653934) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424759956) (lf 131952670539816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430052505) (lf 1117024664285020272) (lf 14430052505) (lf 14430052505)) (node (lf 17114833147) (lf 8191246159524894654478) (lf 17114833147) (lf 17114833147))) (node (node (lf 15944730714125) (lf 756691608145297438) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221912093) (lf 8264898035527627112476) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364451359) (lf 1153057304628690970) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889525313) (lf 8191291202118238208026) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 123158188507292) (lf 1008913530995081268) (lf 123158188507292) (lf 123158188507292)) (node (lf 141300197695665) (lf 9298113868637915480104) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584145481) (lf 8707502788712033533960) (lf 7584145481) (lf 7584145481)) (node (lf 3162395) (lf 9445795937305731367006) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 385039) (lf 1035951068926492768) (lf 385039) (lf 385039)) (node (lf 1513262256791076936) (lf 1026926280236859444) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007251) (lf 8117414146134136815628) (lf 2007251) (lf 2007251))) (node (node (lf 7822122132367603810436) (lf 16107266160) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564823) (lf 139649654702126) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 806241099449761800) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672121417788) (lf 7674539170375017906196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 774711504212951080) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472885) (lf 8855301932278463594524) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051153) (lf 1112503469786923068) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224751809) (lf 8117459201921619902512) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503532199) (lf 125357413318714) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 9298239969427482083368) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 200119438671981) (lf 8191047997842755108872) (lf 200119438671981) (lf 200119438671981)) (lf 3260715))) (node (node (node (lf 147337511141389) (lf 3342703) (lf 147337511141389) (lf 147337511141389)) (node (lf 11215908654132681343016) (lf 139653278687358) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 8855446067257749012544) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 8707863078881247084556) (lf 8121131061) (lf 8121131061))) (node (node (lf 1261021641035644936) (lf 864774700667502616) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416622761) (lf 131955623329876) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 936847138179645452) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345131228) (lf 9445579723841686962196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 17044242358287) (lf 1134999474403246120) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 1026915284315111464) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 999913478498795600) (lf 17248821471) (lf 17248821471)) (node (lf 3293443) (lf 8191246184813662093372) (lf 3293443) (lf 3293443))) (node (node (lf 101166882300070) (lf 1035935129564659776) (lf 101166882300070) (lf 101166882300070)) (node (lf 14027399367) (lf 9297996777246626889772) (lf 14027399367) (lf 14027399367)) (node (lf 8855504637150434525356) (lf 7674737322161552801800) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178813))))) (node (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 3959808045) (lf 1135012668542779456) (lf 3959808045) (lf 3959808045)) (node (lf 745551) (lf 9371810775139363586092) (lf 745551) (lf 745551)) (node (lf 7584145455) (lf 8117504215927661133832) (lf 7584145455) (lf 7584145455))) (node (node (lf 918828892453707914) (lf 3408249) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524526761) (lf 1135033563021803622) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832804051) (lf 9298239982621621616704) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 7305577264003856629774) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893333) (lf 1008889888743620632) (lf 10268893333) (lf 10268893333)) (node (lf 12416524441) (lf 15436906598) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605909) (lf 1062947927746248716) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872510601273245884) (lf 8117504222524730900500) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10551960982613777367054) (lf 864785695783780396) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575611) (lf 9371720700947792756776) (lf 12953575611) (lf 12953575611)) (node (lf 15101305041) (lf 1153057308252569680) (lf 15101305041) (lf 15101305041)) (node (lf 3547567) (lf 8707800054874742849596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 7315234829) (lf 1144024265844047944) (lf 7315234829) (lf 7315234829)) (node (lf 8634058124478226382986) (lf 8265006131814288850990) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657969201) (lf 9445372553860781031436) (lf 8657969201) (lf 8657969201))) (node (node (lf 7600842271574514024582) (lf 10201686040) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 94568469331996) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 1080989269927788640) (lf 14430036119) (lf 14430036119)) (node (lf 2023639) (lf 8191147080333092323342) (lf 2023639) (lf 2023639))) (node (node (lf 10404368998033204142098) (lf 878300893853155356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026781) (lf 9297996766251510611992) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 1153019920830693396) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841345) (lf 7305757414586021543962) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12953313437) (lf 125356003647534) (lf 12953313437) (lf 12953313437)) (node (lf 11806492703664705568816) (lf 8265006128515753967656) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16376496357) (lf 8190984947447971807240) (lf 16376496357) (lf 16376496357)) (node (lf 3293455) (lf 9445732873716808532038) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 13355835527) (lf 13355835527)) (node (lf 129754989985965) (lf 125358688002134) (lf 129754989985965) (lf 129754989985965)) (node (lf 6375989263) (lf 9150620984139798331438) (lf 6375989263) (lf 6375989263)) (node (lf 140753663525072) (lf 8707556834106585333772) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 46732801187861) (lf 13087801408) (lf 46732801187861) (lf 46732801187861)) (node (lf 516119) (lf 102266124582956) (lf 516119) (lf 516119)) (node (lf 16711852233) (lf 9150666050922397696102) (lf 16711852233) (lf 16711852233)) (node (lf 17114816731) (lf 8707800029585975410702) (lf 17114816731) (lf 17114816731))) (node (node (lf 51131384569883) (lf 954849991749959710) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 6641602571436743295004) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424395685918) (lf 891811144321777712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926084087873) (lf 9445723842328297963546) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 160532187676712) (lf 1080971125033140276) (lf 160532187676712) (lf 160532187676712)) (node (lf 1728707) (lf 9150593959243499175976) (lf 1728707) (lf 1728707)) (node (lf 8121098313) (lf 7305577260705321746440) (lf 8121098313) (lf 8121098313)) (lf 3326235))) (node (node (node (lf 900803497552822404) (lf 3195245) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 96768768655502) (lf 1117015865977405536) (lf 96768768655502) (lf 96768768655502)) (node (lf 132505178579145) (lf 1144039661758300212) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 8117459182130410602508) (lf 2023603) (lf 2023603))) (node (node (lf 2080579607) (lf 16913031292) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (node (lf 8255168603) (lf 999897532694511624) (lf 8255168603) (lf 8255168603)) (node (lf 139105067180253) (lf 7305703368091958116372) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12684861589) (lf 878304193193394216) (lf 12684861589) (lf 12684861589)) (node (lf 139100905971869) (lf 8855446047466539712540) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922192) (lf 1153024870713393212) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 9482770506747171700960) (lf 8191291214212866113584) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15503515783) (lf 1144016569262653498) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 7379481350381815316524) (lf 1646665) (lf 1646665)) (node (lf 132507057873125) (lf 7674638242969750470664) (lf 132507057873125) (lf 132507057873125)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 19998916652) (lf 954873085252239432) (lf 19998916652) (lf 19998916652)) (node (lf 1794253) (lf 9298167914032467279916) (lf 1794253) (lf 1794253)) (node (lf 1648379043114500142) (lf 8191345235418162102280) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 43433863667727) (lf 3539321) (lf 43433863667727) (lf 43433863667727)) (node (lf 132504104607919) (lf 1135039056821846128) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832803989) (lf 9372081002112122585152) (lf 14832803989) (lf 14832803989)) (node (lf 16980549845) (lf 8707529813608332689422) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876937) (lf 1035911486507892760) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 891811142040076302) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358985951) (lf 8191345242015231868948) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14966579355) (lf 125355869429804) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 9150368779262130241576) (lf 12819325103) (lf 12819325103)) (node (lf 2105569) (lf 1153043562411065438) (lf 2105569) (lf 2105569)) (node (lf 3227913) (lf 9445723861019995635772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 1008922877850550356) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906611405) (lf 8486403089496225153070) (lf 15906611405) (lf 15906611405)) (node (lf 7584194609) (lf 7305577262904345001996) (lf 7584194609) (lf 7584194609))) (node (node (lf 10134659219) (lf 10604339230) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 136349911810076) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 9150666047623862812768) (lf 14430150857) (lf 14430150857)) (node (lf 16712114361) (lf 7674692289463813898254) (lf 16712114361) (lf 16712114361))) (node (node (lf 120407194837147) (lf 963877533110681628) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 9298059816646293913624) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 1112492472388780058) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023743073) (lf 8707709964190497603610) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12953297049) (lf 1135002772938129454) (lf 12953297049) (lf 12953297049)) (node (lf 141300197744817) (lf 7822320299542938452008) (lf 141300197744817) (lf 141300197744817)) (node (lf 127008828350631) (lf 5682236760618164142088) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277077) (lf 9445723872015111913552) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666164743) (lf 3277151) (lf 22541666164743) (lf 22541666164743)) (node (lf 1062952877965025420) (lf 1117010368419266646) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448463) (lf 7379535397975390371892) (lf 14027448463) (lf 14027448463)) (node (lf 140753663295664) (lf 7674638245168773726220) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515687) (lf 139649520484396) (lf 1515687) (lf 1515687)) (node (lf 15101141145) (lf 9372063014101892137072) (lf 15101141145) (lf 15101141145)) (node (lf 9372081034554964132026) (lf 9445723835731228196878) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569869) (lf 1035914785042776094) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 8855211860285916020764) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194702) (lf 1112510066051481648) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358969585) (lf 7305757426680649449520) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1368103) (lf 1144013270727770164) (lf 1368103) (lf 1368103)) (node (lf 2654280) (lf 1080989266169692200) (lf 2654280) (lf 2654280)) (node (lf 1621357445350228008) (lf 8707529810309797806088) (lf 1621357445350228008) (lf 1621357445350228008)) (lf 3195173))) (node (node (node (lf 900812294652502148) (lf 3342701) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1450033) (lf 1144037463741677664) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118984) (lf 8855337977568157040698) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 8117504218126684389388) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 878288798956634136) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 131954281152576) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 806222408020246540) (lf 14967087323) (lf 14967087323)) (node (lf 141304224719037) (lf 8707655917696434176020) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832607389) (lf 1008898684836642856) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401697948) (lf 9372062967922403770396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490653) (lf 1112503470458011718) (lf 141302345490653) (lf 141302345490653)) (node (lf 9482770504547611443392) (lf 8707854091473201627184) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 3288670217) (lf 954868683447631936) (lf 3288670217) (lf 3288670217)) (node (lf 5436416071) (lf 9150368781461153497132) (lf 5436416071) (lf 5436416071)) (node (lf 139104396091621) (lf 9445525674049088651272) (lf 139104396091621) (lf 139104396091621)) (lf 3506485)))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 4094042157) (lf 1008916280780783688) (lf 4094042157) (lf 4094042157)) (node (lf 1794255) (lf 1144039661221429292) (lf 1794255) (lf 1794255)) (node (lf 925805) (lf 9445732839631948070920) (lf 925805) (lf 925805))) (node (node (lf 1216014783430770703) (lf 3416479) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 864788446912544936) (lf 1135043454868357240) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 1144039663100477512) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 7674539167076483022862) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 1116999920173121560) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393243) (lf 138555109113976) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 1153019920428040206) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153061709118619838) (lf 9445732846229017837588) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14966579343) (lf 1116987274916986924) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 7084360464600666636328) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 5239505895649074839560) (lf 15772475619) (lf 15772475619)) (node (lf 3244301) (lf 8117504250012521594950) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 1080980471888609364) (lf 7315365933) (lf 7315365933)) (node (lf 5436465223) (lf 1026943872020512814) (lf 5436465223) (lf 5436465223)) (node (lf 8657969233) (lf 8707529812508821061644) (lf 8657969233) (lf 8657969233))) (node (node (lf 14161240211) (lf 11543863340) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 95668786282536) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950551) (lf 9372081019704308629600) (lf 16711950551) (lf 16711950551)) (node (lf 8523849851) (lf 9445579720543152078862) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618171440365453450) (lf 1116978478823964700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 9371657643955939688476) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690001951) (lf 990890334647713818) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590881) (lf 8707755000186771390490) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 105563720745112) (lf 954870335466537012) (lf 105563720745112) (lf 105563720745112)) (node (lf 141300197728433) (lf 8855337967672552390696) (lf 141300197728433) (lf 141300197728433)) (node (lf 135255433986214) (lf 7674485120582419595272) (lf 135255433986214) (lf 135255433986214)) (node (lf 3424537) (lf 8707863122861712195676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188989886728839174) (lf 3440993) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3288719375) (lf 1144031966183538774) (lf 3288719375) (lf 3288719375)) (node (lf 1712209) (lf 9371783757939645825076) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 9445525676248111906828) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 1867915) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466535) (lf 126455514972206) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 1112466082901360648) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889361469) (lf 6493947549655459119124) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832345243) (lf 1134993976845107230) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021037) (lf 7084360458003596869660) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918370892693662) (lf 1153018270221000752) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358772929) (lf 8707709976285125509168) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11342766243) (lf 954865384912748602) (lf 11342766243) (lf 11342766243)) (node (lf 12027664488512367419398) (lf 9150620980841263448104) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846266603) (lf 7305604282303086018568) (lf 16846266603) (lf 16846266603)) (lf 3162411))) (node (node (node (lf 1155085) (lf 3260783) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 136354744262776) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 9372026955618059157562) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8191345237617185357836) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 810731505138958360) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 123158724870216) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 891811141905858572) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527069) (lf 8117414150532183326740) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730829) (lf 1035935127954047016) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 7084324435803647606824) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1153030368271532102) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 9445795912016963928112) (lf 3227907) (lf 3227907))) (node (node (lf 3288670217) (lf 125357211607104) (lf 3288670217) (lf 3288670217)) (node (lf 5436416009) (lf 8264952087519248678956) (lf 5436416009) (lf 5436416009)) (node (lf 139104127590573) (lf 8191201120230085984264) (lf 139104127590573) (lf 139104127590573)) (lf 3506487)))) (node (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 368653) (lf 1080973874818842696) (lf 368653) (lf 368653)) (node (lf 1925315) (lf 9298276000423524368428) (lf 1925315) (lf 1925315)) (node (lf 1056881) (lf 7305550241306580729868) (lf 1056881) (lf 1056881))) (node (node (lf 783713206178758790) (lf 3441023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880040) (lf 1144052853146370172) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038163) (lf 9298239987019668127816) (lf 14967038163) (lf 14967038163)) (node (lf 974935) (lf 6936768483318561112078) (lf 974935) (lf 974935))) (node (node (lf 17044376608787) (lf 1144021517937393688) (lf 17044376608787) (lf 17044376608787)) (node (lf 1126004372998078618) (lf 7084324427007554584600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053717661) (lf 990873288056397844) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 8117360110635189665818) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076303) (lf 1144021519279570988) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806208975238779568176) (lf 7084387486198430908456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 134156258156770) (lf 6936606350433440595976) (lf 134156258156770) (lf 134156258156770)) (node (lf 3162383) (lf 8191345269503022563398) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 1135023667417153620) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 1035953270298558510) (lf 6375989319) (lf 6375989319)) (node (lf 141303419347153) (lf 7305604284502109274124) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098979476296319124) (lf 136350717116456) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868569) (lf 1144046262049292400) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 8707754993589701623822) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 810734803673841694) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 1026913084486516764) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 846773490995847216) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889394241) (lf 8707800036183045177370) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123158188507288) (lf 125356406300724) (lf 123158188507288) (lf 123158188507288)) (node (lf 17248559289) (lf 8855401018067335692328) (lf 17248559289) (lf 17248559289)) (node (lf 7584145449) (lf 9445372551661757775880) (lf 7584145449) (lf 7584145449)) (lf 3195163))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524477583) (lf 1035951072684589152) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271052884099144) (lf 8265042163909842763828) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007219) (lf 8191201122429109239820) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309074) (lf 16107724912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023615) (lf 102266661453876) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 846775145363636232) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 8117261028144852451348) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186381) (lf 878296496611885096) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 9371846795140289593372) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329693) (lf 999902477677985843) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224686305) (lf 8191246178216592326704) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745419427) (lf 1080966174479351866) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 9372026945722454507560) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 200118633340972) (lf 8707556831907562078216) (lf 200118633340972) (lf 200118633340972)) (lf 3309867))) (node (node (node (lf 147337511141389) (lf 3391859) (lf 147337511141389) (lf 147337511141389)) (node (lf 91882494649641645491191848) (lf 139653279146110) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8043744303020015894674) (lf 9150593972437638709312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 9445732841830971326476) (lf 8389566549) (lf 8389566549))) (node (node (lf 1261038683667218452) (lf 878307490654584856) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416622745) (lf 131956428636256) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 936825696293617676) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345131196) (lf 7674737328758622568468) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 34636696870927) (lf 1135014319756378152) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 8486276985408123666472) (lf 8523341883) (lf 8523341883)) (node (lf 15101305041) (lf 1112511167710609488) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 8707755018878469062716) (lf 3318163) (lf 3318163))) (node (node (lf 96768366002312) (lf 1080969473014235200) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912455614601) (lf 8265006130714777223212) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298240007368015970476) (lf 8117459179931387346952) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p33964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8400b80e109aa1e1445348039006225c3f647858036125c20d800f07be0b3c16682eb05461a7c0748785141a27bc028890502061ecc3c487f105920dec1ba83791482275c4a3854b127f1b2438c490583a616dc51a4785892e106c007801b07be0bac062907303ea1e123f5c7890fe20b223c2c0e905a20b3434f807500e604046d68dc10f661e2441d84990a5a06040d1894485cf1a84459841b0036005c00780070f0a1acc185830105ce130c25b84cd01c228a44dc890507be284403585a7818a41ca173c6a10f0a1acc18282cd05ce12ec2d342e78d421e1435982e706160c1416688b3001e001c03587eb0962169a3f5c6a10d660c0418582d1059a01d40398017000e038426a87eb137628b44838a15018a039c028895712951fae35086b306161354180830505a20b3403a80730fd6250c4d888f70e66039c4e7905d127d250e00380170d421acc180830b01c20c1416882cd00ea01cc4ec89ef11fa27ac06280e700a2255c4a149d9800e005c35086b306020c2c07082d1059a01d4039873313b2039c4f3894720ba29024f3c07500e6039c0628269144e256402889578346128c83847eb802e001c0708423082601d403990570a42039c4a789a1018a1fac50389570e66068c2a68a9e8fd71cfc28587eb13d5268651e873f13dd253e4e5873f13611e16343868b137e1a2c00386870d121a1445984230826005c0078785097612dc25f806b0a42038452c8a31121629e450c80c50a161fae0288dca8f0b1a1c52342e78d420b3418282e70962130c2d3c9f1148a1cfc3998a5104d22952173c5a7060a0b3435082e7145227bc25b8a2d0e7e1ccc51e82691481169e1808305059a1a844d889b9096e26ec39f8733139609a44e742e7802e001c180830b01c20c14459800f0d06169c4ec80c505ce12ec035904f19b50b9e15182e713e21e144a747b98fda1e0c3da80fe8b4f0c1416782cd116601cc3dc89f1129e169c0e8826d13411ee645987eb0d5e0c143dc89f713a716542d147b991661fac16786a10f72243e33485b28fd71fac00b800706020c2c07082d1059a01d403989d30346243a3dcc2cd059601d418f84b711662764062868305ce0b3c0398a1d0f72276c2d381d104da268a3dcc2a30e66279c3c2c0ff06461ee415a87850fdd287616686a10e2d27661858305059a1a8447e8905096e23c648390570e6609a448e47eb83a61fac2d388f1129f0b34165807513b20c7c36486c314aa1c9c528490f801e001c4878a4b129e031425d806b143a014483249d3802e001c180830b01c2003c4e9890f1496031425d84a300d62874839c05120e30fac6e349d383a61fac2d388f1059a0b2c211841b00ea276418f86c90aee153a478c2cd059601d425d84b70b8a28544e98733063e1b2451347eb860a27c425d85c513d5169e34182a306161abc18282e706ea0c8c16487f10f121fac15a80c503862414478890b096e415c2fb85a69fc703fc1648fe30f6541be0f285b6a0db1a143595067871a1af48338718a0d723344538017000e22ac06e80c30aee06b483288aea0d319b417250678846106c0d5855090031a5415f439f90020e7a832c07500e636b46e681811b81418e1f48ce0a0c3280c3a38a64a0bf1e143dc505d8a9a068a82dc2a90d461b2433a498f931e070c4df5059854e0aea15fc2a7057d415e48389190e7e23f282ac11700d5414e0389051843e088472a4a978e7e2a5a827c0511191413644e883a84d31af438b426784ce0b6c134504b8b06044c824c1690381411e06588110f5f21e43d7504589ea04ca15cc2a705711c1e38386590e05410e1548318975b1a3c382459986ee0e9c1648fe31001078635281e10b3216ca2d0c5a10cb6169a5d5cbad174e1cac5d55041990232cc3a18cb4a07f0b3416d8200a07b32146668727199d40ee7118ecb029e3aca81cc6930b391d5e3ab838d0e3140de0b2903580e200a404143bd877a0ebc1725033886a111421d8eb91d8a0f14818c4a307bd218e1e788130b9e1dfe3bf8862a05f177c1e7902d90d240ae441880ea0530c0c101902785b60f0a24ec69f09394096218802902e6020a1f0c3c507c1408e54d8a650e66280a810c303060e06fa102c1dd0b6d07fe0ff82cf0409407e03980a2a03b07942ca85b2a03708ac80cc07b0502405e3ca88930fc9405603980a1014601a403380f5072a0c1c7e35013885a01c4225804708da020c0d480a0a02318bc2ef4fd180e23f42807c8910fad403603d900b8f2e1de63bc880f079d40263cc900790f2211a802c1f50391400e0fa80568fbf1dfc3ef5001821e036a7ffc64308e13ff61e781cb1ff7204c3e9c8510fa53fe6227826c8fb3224c3ec4ff784ae02527fac0951fab3f543ec4ff3889e11ba7e7cfcf00f53fc60f78fef87da3fb601880569fd709541054fe983e2072243fc89710fd205e44888169fcf1f3c449878c9fcb0b243f58fe3913a1fc27f0c7d711221e4a7efc03701293f763c98fdb91221e7a085c10b05c93f6644887bc9faf1efc7eac8930f413f4e43688510f353f4621680849f9f07247e6c7970fa3220c3e84fcb889e028a23ac411083211b2239c473081611d27e4c2c5058e0e8a42cc85b10b1126623c84989f8f1a940ee82e49f8b0de41d34fc383ca16e27e0c1dd0b653efe25580ef09b90e8617483230741) (ReplayFast.packedGroup 6 0x130417389b3128a24ac06d80c120c925a62128019118a1cb4474494b8d4a26e2491c4c10b9a289a212c2710b0600641388425124615dc35e86a30eae1c641c98397129625a43a189789297266c34686fd0bee26c43a189df129626aa4d8c5c913fd266e2e48a7292471af42c189230dfa26562f788d68f0b227444244258f0a10924a5c20713291096472827100321ce44b486a31296170c33489fb0b660b6c212497380ea242e15486c9063d1e16138838d0d4610962bb871a84e3234c21280190e821cac1388785121625cc4ce8361133523c62fa87068f0b006439b88e504d209c2381c0c70a1a048476f427180321d143958741084a09c43548913130e27fc50585f50d7a1c0c37e83690d1e135c3c281ba884b0064212894f11e2268e505874514d923c600c8425122609c44d189f30e8629844788a58935f2014444c88b1111268e00c89130d7a1d144aec96912971a8c2e189fb13ee250e2ca85b305b61c5a212c271003210944a58943069a25724d0c97314da1c8453449738e6e1cac54f495d92ba25cc39b89e51342081c4d749a180e60a3c133497380e6276c1da820704ce268a4aec95d14c21cdc547495d8e6a1d045344943928e070c4a1494b803209c4212835d129609a44ae872b137525760e189ce926324c4395893884d31a8c1c68268929700644b7872b13020e3435e89a0884b084c46987410e6e1cac212894b071a23944abc6a304d1252e54f87070bde29f2212c42508262a4c54787070d7a17f4175c68d0e0109c6211841304e2148c0b482ea92171d043958a9305262672175c0190d5209c426b84130846148429182eb1296242c4698741116e26fc4d8490b929e242c5368785037d242e03887451216261c37b824c92970d8c1b4895685d7006413882eb0e56234a175c4130846148417588d30e821d144a586590d7a26044e28a0a9297252c37b897312ba27fa160c2a7058125ce4e2897312f1252e37f89238d1a235a138c019091e1234491816f12961ba437d82710376253c4e58745134e282a4e5c019129e29b44d3c6a313a5253e395872d13e509c600c8361076a0eac138898b0e5624d44ce4271803209c4395894e84e3414c4d0827100e6168413389a69343260449ac6a30e2d248e49189cb126a27643a087370e5626844be897913021af437f89738bde25ca4d0c9a112091e2603a82a90f11271649a89a18426070c4c789c51342273a4ecc96f1377070c4dd49cb9226147c0dd89cb13e61cb453689d78d461af44e9c3990e2d272e3a0872b0e8a282c4ff86bd0dfe25762f789f69247234c21184130e821cdc395890b126a248c09d852712ba22dc4dfc29311b925764cd86bd0dfe26c44ae89950bde263a4d8c0710489266e0388a9313862672491c9bf124524d615382fb0579242e4d8890a924701c44cd851f126a248c4e1c5f50495266e0388245133526fe4df851f13360a4c54749bf926a0a4c49149b18e821cac3a28a0b130e27fc35e85f50dfd268635e85ef0dfd255e4c387451315253e2d08a58929724144a3c96f0e6e25f24a1c9bb0e6e272a489c90b14d21ce44f9490b8e6e1d14503490793161cdc4cd49058b86241439b8a5913a62972482ca7913a62a1247ec6a320cd23c634685ef0b3a19a437e478587321e1241bced9028a3bda403c6910e011e1e3c388068fe3044c06e47ed823601923dbc57f0a451ed644587b68f130e1c18c478580ea01cc07a905c85cf0bec34b82a705cd006600c88e085cf0d7415d40199166106c00d800f0d420b9c24b80190b4e1e14263868907be26cc35982cf0b8a16dc4e147858b4e006417386a111661e144dd87890d0e1acc18289b1129e1d1c39989c5139e17bc35e86fd05d61bfa3c4c5a7137d1e162d384970836006c00784cd07be26cc2e289c3137e1abe350868713720b3c35945a78d421a2c18086b280330b9c24b86a11166106c00d8017001e001c15780190d661a1c34486af09a21334070806b07be28c448585a714311abe35080190d661a1c3428a590d5e196453c872514fa0e3438b46af8d5e29623c1c0c501fd1abe4fb873f14f1006645981f500310c2e82687b285d7108c209878880330b9c24b801b002e108c3c284c708fe133418586af060a0b2c45982eb0d42109420d84130032003c47883e511fa1e0c82b89070e8e1ccc489891d0d7a19d42cd85ef0dfa1bfc3c4c16f0a451e0e16782cd05960bac151869f00ea03a43c18a2d120a2684399810314821ecc35e8789063e1fc44eb837505911e0e07482a30d3e01d423c8683018a04043d987b50f121e0c41d87ed106e126415a848506420c8c2af904313b523f634f89ef13e623f423c8683018a03a408087b30f6a1e243c1883b106e12642af848491e31e1426384cd06161abc18282cf05ce1a844e988f1080216da478c497002e001c15780e105a20b344fb88f11286243e16782cd121e1c5a4a1c423083601d4039854f0346251c3998a2d1286252a4a3ca4112b2250e06290648f0b0c1416782cd05ce125c35088b30836006c00783df0f0a130c4a185c5128e27ec4dc89f6928f106c007801b07be0b3c4a38957137229743998a88937316542da495794fa1ccc52c4947859e0b342db8a5d0e7e09a4542494393d6285439f8733144609a4513478585ce125c0078007061601ac18288b3055e)) (q (ReplayFast.packedGroup 6 0x3e62505c0711415292e214858708d9282e0b68a0a948f0f9c1e74a45803e109a520c0fb01b928f632d86690e0928e6214858712b928d61258b4e946314742134a2d8d860c6a514c427144f0f2433a4a2384a60a0a50ecba506462e7250cc55f0a2d28564d881be9423403c4324a0d8b2211c2505c247010d281e128820a94071ffc3ce49ff8fae22443f148439126210a4fdc07313ca001405049f790d6401c28b49f389de15524f8c68f0dfd27be03a89eb816241124f3c073007602824f2c43100e6277e0b6808293b71a9c351854e93b30b5c33885b293a705bc0e049cf827a09624e5c22700f91f0e43c87c2938b128c2a746e58dca1bbc33a49bf83e2406a4ddc6b109b526e64cd807a9367104c20580a093630ec41df82e49357103420989a3855a0aac01149a180f2266e7e985e0932b07dc80c498f83d60a124c0c6ad0ce91fa642887e892fb065c2a8497988ba101c28a4973802e0024219808892df06440ca82e492d701fc49fcfd30bbd155e428886c8aa7155c20b8552927310642108550926f1a8c1c9893e8e331a8c38c491386ae1b0c37f40d1854e034417f82bc86330aa418c48dd8b1e0702464c1130381106e20d8913152e2992462c2d1059a068a460c5710a4d20b641684089177048c41848af88ba22ae3ce87ff1069229e2c1852686330e4418c478f91061e3a44dc63f08e11e163c2889a90cf224c43340078e3e001a401c8030569201626d84d50e9e1fd634486b286270a9409083128f3f0a941894599913a226a20dc91314050e9e2748181024d09660558126811f00d403d4033811e22bc0198259035222aa12cc08f115e00cc03a8f2500e2395c0a285831ee105fe3d0812391262032048c81710c9023e03a8f2500e63aac0c08f7502fa05fc6ab80711cae354c04785711ee2051445581b10366229c46282f3074e201444587f50592096413388ba811f01d479280731d5606047ba817b00e2395c211841b126e155446488c100f21e743ff882d011e237445d408f811e0242056c6fb0a4d02460918408806724dc0bd80731d56355c03a8f2500e2395c6a98939034a069c46288a705e602446f7896b08023d8c01b8032812324e40d288a7034e2314179893702f601cc7558d5700ea3c940388e571aa600bc019c03311221e4c03c40338f3e1ef40198091080e096409380ad0b3125660938fd90f25254e4958078927322ac49bc0751e4a01c472b8423082604ec09e81451de23dc4247852292570f3401ac79d0ffe2052019c093012e00d4019859891fb206c44187a291ef05bc29348e59096224441748e19fba024a46ec07304cd233608b80668ff3031415a4703913a1fe2134c2cd1075001e381858d000e09a446b45b583ba16d2134c5ef0c8d001e46e870311ca001c26182691199001e4728703000e1a8c35e85770ead001e00c88e50e0606cc00b80071232238449581b501b9238600b80070366038c47e8577036a06b44708a3911ee254a470c1ad036a15dc00b80070366038c3948a4111ee2562466c8cd11c123f649b8729127123de03a88f70b1a25bc47e86251db923f60c088fc92df189478448f78186031c47b48fd80e601c470d8583028a3a2a472c8e50e06006448c8a030e5223f450548e58e06239447ec57711651ee63dc82b491cb1cc43a1801912322a6a381c01911ca1c0c48c88fc8e072394381801892d7003c00389698236019a381c30311ba1c0c4b2c6a120d91c0e38188e091cb26544728019052a19440ff89618836104c4aec40308d9253e25185509287046c0dd48e591ca250a4a3c4030405251624386749287006448c88e0927b0e5c498c1d904d9248e335870085770a9c17e8691057524760b4852292331a84184906c91fb23f45308a8b0e8a27fa47ed06111fa1d044f948fd8e861d1453048e985b60b3410148e591a61d1446242e785ce408a41dc2db03f91ace35083090d651e2635086b28e2f044c06d47038e82234a212c0d50a4509c63c2883a80332394212801904e20b9c35e870312de1a8c2e18a5d12862962381c0190e8a09c421288e505ce1af44ae42e7929e268a138c271022623942128019125606bc0d5871706a222ac47481130846104c25984bd0a460b9c381471784e206bc47284250032108c2098789126223f41c686bd09661c5c29187008f1309c4472842500321e24474c8fd11a61cac47447898f1209c40d581af11ca044c49584250032108c20984b30a461c1c381891911a61d0446e470380ea25bc4b58961127a1c0c4b249198bde17d44c74905829a390a472c4250032244c4a389a1071a241438bc6a30cb21c5a464c39312e50ad615182b4884b09c42678425003122ce35186bd0e29109645982e78b9a2322138c01904e21094173891d12321c8447249199232260454f87391416248c5208945018606cc49c49458366290454f8423082601d403985291272144476f8e8b0aee06b4787818112b1247600c842505ce09c400b8007123a260454f87391416248c4a2491d80320b9c138872d0e42281c00b8007123a25160d980dc923b25f426085cd1445246648c872112390b9e45382e703ea22ca173c96904e2003c00382e7090206cc032906a92570a9c1ae82fb0d220af2173c8b304e225a41738018919b1ca447442e7801e001c03281ad036615dc00b85cd119a) (ReplayFast.packedGroup 6 0x41c08882e4a1770f040de50b9805e097404a50b7805e0252856c77b0f2514ee29d877a927f42b403d90ad127e3e1a85ac0b101b942ce3d0904f00f542c60bd903384a6025a818c25304194056364839306353f4e0c083a70002024a7dfc2570c212e9630b8f86953707e40fd82e4945b114c02380a093d70b94487c3bb15352276129820a912f3f6c44ac2531fbd224e2748f84912310d4050804708823de2441c2a91749220601d901490e31124819485f8d4e3efa42dc43720d50fc621b83f090a30854828470d8d46243a355c4512061126634f84988d371a64355449b8d3e126a1d0c69b0e190dd61ba83a0909705444f54809855228b23ffc4551fa51eee40487ba8f031ffc3c047e18ffe1f823eac7ff0fa91f1e3ff87c68f531ffc3d448239126208a3bac8930ee91f3e44987ce907f216c41f483990b620e2415c89711291f2644e87c88b2721442c9477791061dda40dc88310351dee448877a8ee722443b94829912221c2413c8911095195644086548b27217c2c9440990521022412c8270811208e41284088fef20ac204477b90461022164c7f70591000e3bd80028eeb1dd400147818f02000a3bec77d00051dde3bb80028ee71dcc00150af87f240ba855c1530106103c0994fdf88863f7a4b0c58d12c116d635285b4a0df1a9483747578d461d5a822c07520894076352901c840b1a94102413580ea04d2098c075026104de03a8136827301d409c4fcb87f20f3a1f2c3c507c90f761e283dc813f01cc04f40a780e6029a38ac6a30e290c7e154831e8e3b1a8c38e413380ea04ca23fc3c708fd021e0388086811301c4044408180e2020238dc6a30e3502e615680b8857b0a9c15e4fc38d4a3f0a2dcc6a50b7116c635285b09f831a947e045b38d4a16ca2dbc6a50b6d0f8e1e283e287bf0f141ef459b8792166a052c0730149028603980a093b301cc7e5408580e20212041c071010512ae35384aa8ccf199c4ec50a3889e279a812c7591231006638f8018901f01c481247959f0e1e5472d8071086205b404382130bbe219443488911106160c411880f08120f4426f880d8902148a3cac80d1ef23d447c38d5d1ab61e54039804708a6407c050825104be05ec0c5819712de3ca47c283bb044e13a485190ab038204444ac8ef4a157156c2c48f890e16429e308854510f321dc427c879109d256609e8958a14704ec0b48ef512b302ac4ac807e8f2b20347bc8f511aba356c851813b0f2a42a477a813d214e3ca2854c041021e009c83cc40100cd1e5675790a302763e1c6f9802f215201d43ca80b1215641123cec1230f191e568518df31dea00bc856807b07f21e54449878d0f3a1ffc40a9078a15b089c7c35079a0f20f32854ceaf101a3de48518f8721523ca2830c4f320c142a609e8ef50b06044c2478df3005e42341f384d509463e140c090a8a15705ec854c09320f61e82853c4010b06046c03681b9214b07ec0fc818d03120b92851d0951f0d42862778571213f11444a7509d823207ec032508b821e336c0fd81f912de422c0db49eb80e627aa051c0730b06412c089848f077606e44b7804504be028c84dc40b082e148a84cc073031641140de8011016a0eb41dd809f212f097c172487b90a221ea84ac22712d54246385861092fb1154277857112f9422e4b78073075a0a2c1728043013d421e08d81c0a0f7224c845507981860152406c3d31f0e203409d90791cb601c42188af9010e41ec6f950799f0e3d44848908707ce41e2849c3bb2109421e1e7880f11061e5c84350919f0e37cc847c3ed211b08e4806508b8f2a41fa844c78d0f42015404980fb02f606e2842c03d2109421e7c3907f844e01ea554c213205d2036554880d20fd421601f82e4901b0f9c22f88311126203452349df80e210c44ef508381f606e283fd07f1551420640788830f2e272a83fd07f1cb62be4202507f87ce41f68058078955341dc554507b84262f8257cc071086205b4012808295532be472d8071086205b40418aa9004a0fb46f95079823601b41f585a1192608e41488c08a0ef01e483ac79d0ffe2054838c3eb079d2be61f785a115f11e463ff8790a0db413c03c506b87de117a1f8c3f108bd01be0fa8fee80db01b4002806e90ff10a42c284708fe70b2432a887f0fe5419e3468704a0cb0bf406d506189e219d2528c44114a1417610690578fbe1f123dfc8930f7d3f4e03984fb033e3f4a829c78d209f224c3ca50238ae611aa423c84710f2204280dc4ef0a45406652384dc9fa704cc00880a093d7062c4f54f0f8d8e1c6276cc6d90bc12f861f9902e850b01ec80b828491172f845e4872b17c51f5e44587d69d170e5c1324e1b80f6405c1414c1b8e0e092c60d4cdb8076009c0324ba5945a149a18ec2a907220c724fbc4070db227da5cec2a906391ef63de80cb11221eaa5a7c11b037d2a7e08981b886970e741a54a9b823a06fa54bc883101e2a4e1f983ce93ef27dc2f047cb90b61f2a3fecfd90ff92a3e1f683cc951708cc8064a89802a109a542c5df14fb219444887d7041529e6240892b925601fa539c8650bbd1eb644187ac94db02ac0954a69879a29963de888b9122202a41ec88b107929860ec826486370aa418d486d90a221b42ef4a0b8862282a52ec03b203d230627788c094b316042934a55805a0152528c43b088a))) (q (q (ReplayFast.packedGroup 6 0x110489751939be63abc8c0c02f07f2460244bc8970f15039647e8fde81bf039400480dea3231e848c7d04f231b086403d5183880a0f9c6f98e5b23063abc8c68f832316011c22989591ab635748c38a2d2202407c25a85770b1e43b412883e51f0a3e2441185a90c3e1c2c4398612a31b460c7578df312b2356c6ae8583230e462e7a8918983ee08ac7e75187808e114c516901f04be25bc1dd9185823a07028c1cdf3005e46060fa879d9f961e7402b517f8316029a8bec21f00f545ee0c590e6a2f30e3c404517792b244043bd5175845645ae7f8912ba0a601ea892c14b0906254a549c7a102462a4a4acc0bf225644944ac843302da05940128f831dea02141208f5122d63de4020896907ce120c7f48ffb079945ae4ac9125004a45d4757803b22d625a23d8c7df0f6145ae8bb895902ca3bd40b6916b1f0545de4ac80bf224a10cc012808504823d4489588130fbe3faa8bac959017e44942198025010a09047a881651dea054c79480ab225600dc3b991738f9a3fa28b5c3e722cd450e18481fc92b3396c892912b22863abc01d9173145a05ec0d2819703163e1479484e912b23bd4013916b00cd45ce8a18eaf1cb644ac09d8f7900fe1e6c50187df225611044168a07224a00ec80f809f08aa062c7c284e91e5145c612a84410c4616b4307887322df1f647f5516d953601928b5c401224945a603f8fe11fd5450e8a18e5aa2cf120c1e65157879a120c77a514384ba459a892d157228605b47c181531e52138c89591691ef2114c0238a2d203e05ec12891250f8a1f7c1055169a2ae37cc0b28ef502da3e0c0a98f290156120c8a05143a2ae05b47c181651dea3abc24191431be5146e28e84ef09e6146c38e876ca2cf44ac09d914aa2cb062c052516381563ca28b0c7710ede457e35e871ca2bb0e4c364871ca2b7188c4ca51598b2a16ca8abce5b225604ec6f9915580fe454e3cb9151a0563f2a8a7c4492171432e22090caa29b102c20c85fca29701fc8a4cfe104154516050804305c944ae05f8213225610cc8a28025010945168a28df2a28f1ebc06650ef889243ba8a2d12b02ca3bd40a98f29015605b47c184e3090645047bc91451d5e28b40bd912521da449a8a2d12b02da3e0c0b28ef50906450e0a98f2901561e060178781102a0f428a0c03107da1e0440a83cca27f138c054812aa27b11542aa513b89d220b43e381268233138c095410b8232042a89cc3e712d144de1eb9135a2660f32897c3eb225d44ce40b880aa25f0f3c2d6880b102e0f62895c21f1cb52a8e83688189123205c3c540bf817e2a8c75790ed112144a612380809f0f44548984aa3889202fa49fca7d0bc5224644880be8f2b1e0440a40bfa25e3e0c7c3893f1cb602fc757912b0f2a065c7c2818b1e5213a40bd8221081220b441287f70f861f54815855722623bd4014912907a20f3c2f181c91be614440288113154544c60558141024d44be49f8e5b017e3abc8958795032e3e140c58f2909d205ec218880f010e3bd4109912d8156102441688250f861f5481581270396031c1e8512b8f2a02fc75781971f0a062c79484e9127e396c0bd9125224f1f0c204511d9fb6024a3d2c7c30f4a024a05fc93f1cb61e540bd80bf223a3e1c41687c7224a209481587d50442449c6f98025225343541e881cb1dea1204157810f01c9449e3ca817b017e447441187a1217d449609d815302ca3ca412c8ef4a23b138c2708f29031e3e1205fcf83223a084c49f8e5b15f237cc017879502f6203c77a80bf0f42024a891c18d026e448640488a6817f1f3c0918775039602fc1e8511f81323f54105511d927e396c88dc16d0862021a88cc519222f211c86a511594ca4352889c01100cd44460208022a21f18542ef510d8da618cc2f0510984364422885c4a307b944261299103220f1e8404a51038fb2227287dc781105943de3ce83ce8f2b3e1c3ca861d1ea218647c483c121f643da5f0c40b01052a1608d806c8f2b1e547c18a851d5e2f8487d9101220644163bd8864a207177c7c3510189c6138479487ff1f0943ee5f08a85127e396c3ca8f8302a605947948ef509c602ac757882d0fc21e04105802d04a2027a5f0c7951f0624fc72d8a851d5e084c87d80870102102c5d2c00501411e5649f8e5b150a3abc7c38af90f2a27ec6f9822d0c3a114c5f08f78950b2e9454250f78b1e06f287ac5df205a4352542cf8721ea43dc12e8a84a1ff082c3f0882ca1fb1ddc3ed50f7927e396c10990f71be6009487d8080a1ef00bc49f8e5b042643dc87d80870102103c004802902663bd479480ab0f0143ee49f8e5b02a605947948ef509c61dec87cc80b21a943de41684df09c63ca40a981330012020287ac93f1cb63e1c7c18af91be61e54879d0ef0f42219c878c22d20211e5649f8e5b02da3e1c7a887950c323e242c490baa1df00bc7fb50ed888a11247c281971d5d43ae38e8768a1d30f040df50e782a2430a872c5770aa1438e12e820aa1c31e4c03e50df84c20c6a86ec4e11059436e4378a0300f543662718128a1af052c03f50b582a242d286ac48307a1434e43d860ea1a31a5c82c50cf89c61dea866c4e314d9432e2d683d8a1930f6430790c790f6207a862c5a90e121832861c0b10265424e1d69092927f2e9449f50c189d2256285fc02f012542f6119807a820f) (ReplayFast.packedGroup 6 0x1462947c58f07720702424c7c710914a360cc81bea5170c4441687e10419044608883bb03814a261e69287908e1452942c70b16d14a0e0878027075a0ed41dd90d1210a02bc8b652818316028293fc18b214549f62199034a247448c099527b822a0adc06d527980620f5a93bc8bb079949d60a28078a4e701e48e3c79720560f425f0c3571011180e0128be114b9096627482588bf710cc8e344118bf61044301527183ca16ca937c1d903f91eee08185670f762172936c4fb0269077e01189a303be0b92360c6bf0d82109a935c195014949a612a820ca4cf0fa422e5265886205b429152638852161c2384b9d870e2e72930c04708a6407a3fcc67f05e60cec3fc525f80820f7c25c806687470dec1d140d186ce034292ec12d0639496e5d98c950b86324292cc73905ea1a6c4d7c9af0745495e35e8718a4ab10ac2354a1989c22862929c18109d2227404952518876188422f524f8aba116a926c5cf0efe207a925c3990e3949262c09210a48f09743d08fdea23b054c88e524582c2021a921c5230a56137c36891c98ef621942f049a7883224e649c89a70a9d29063c78a40a18747248615241832e06fa91fc157213148f60ab923b89ea148a91cc02902e6022291bc487091a46ba91ac159218548ce0b690eca46313d409b410d823a0434172511d831e06e23c5d11d0f1548be8038512a45b0544915c18f218548a60c581b8a35713ec8d55227805a489622a81970141488e12880a4a443063c0de521f8782070290ec3c10541486e88e882e906b1ea441a52198ef620ba90bc0ab09c643ea3eac7d510dd48563c88834a42707d47e7c21f1f9d48463788520952f2a5c4194fed8f1a20641ec85bf1fd9483e43385de90b7216c906c8ab00f5482e2718822a27702ac89d513d832e44f2904cfdb0fc5481e2b78526a40b3fa47fd83cea4071f6c3e88fe8a40318bc81751ff802201aa8fec69520b13f9e0fa8fe6a3f7434c3fb51eda3da0f3a8fcd127025547de1f691e8a3eb18bc85751f38d862e728f8c22d22093f9e0378fe7039147be08b8cdaa20b441480851ed9ff607228f5c441104547a687b8ff0a3cf086c8f2d1050bbd478e01b8443012529061e68055090229028f0c3e700d9477e2d384d6a3bb086c1054893826e224c09951db88a601041f0888107bd476602083c508021aaa8ebc4491fed475621881610105474e12b8fdf0f46206c86551d1a2ce202c7ed91cf84ba3f7a8e6c7d7079d3de67bc9044a397032c000805487271b241c98934a3930e4409b51c7848202128e2c25d223d470e8038408a3831e2c40b90caa37f438c7ea8fdea37b183c8ddc87b0f4d46de40d87c080071f0c001515780763f7454d9156a2c715ac2905157822a336a514c4ef085e15ac2918527091a121c37391af14514406222877a9fbb02847ee901ea12f402c03f506d89de41562b585229fbb0e5484b4f8584a2407a7c1c15d016204da7bcc19d084e04dc365831a9ea313bc2904839a0da1e3232ac4e9024d13b62c0852089d7010c02282e4890b13ac276848510721952794d1af084d3bd60bd80929d5f009c82a4df380960b92534c0b1004e123c08b80dc92b3024c7ee8078892710bc37b84930a51225e294813711270e4440440bf817e46dc7c140bf92b2224c05f8433237237cc1fc8896913b208c3d0489792b2224c05f8433112e3de444e8eaf220228b481b817b03163bd4794848314d244c244ec0bf12b2224c8768f51086646e46f981ef005e015c3c687d902462274044802922ad227605f8959112643b47a882131139225e4ac8893017e10cc8dc8df30062225c7578f85206e020c77a8009000a120c0508417228204cc8b1489792b2224c05f8433237237cc01890ed1ea207bc44b8056a37300940414f85817e25644498433010e40dc77a821321da3d440f7817b032e062c7c28f29015613a43be87750eee1f4c3c687c1038a01640608126817b08540e280bd0eed46de05f8959112643b47a88af91be610cc04391b384263fa43e988131f9543b62198241010d42ce3d687c09cb742cc7ef4893a1da046c4494d5b888e060404b48939cb6224c8d28f509127224c87689591ab6009c8d98067002246d606d869701b9356e72d8ef51ab63e0c6aed0d5102a280c8cc4d5ba1da224c4ac8d5b1aba01b40fd8583037207041d683c1153603d426d84d50d121e228d9c06d00ce07ec008905901b54696115917783e23f3a845c19708aa279a449ce5b11263d441f391b0912743b48d283e711263e0c20083cf1ef2202c2209176912746948768d5d1ab625648458e5b1dea0f9c1e7880b1fb2160c08d89591ab6357484c81b91e5205ec0cb8893139d46c6115900ca35f175c2ea8674a323094c8c88fdea1a3036c86880dca35b1a5416051ab831e04ca8d2d0ed1d5e10048d251a9815604f41d351a78de217fa8d2cf792347110c01b912ea343087c8715199843e435a8c9c77f0ba5462e856807aa307418433a85d7084d43b68c991831be6396c8cc918b1f0625646ad8d5d220246842298047145a0f7c0bd8197092e3e1487691870ab6150c411884ca3433e0c7bc803107e62564880919f888246762d683d92337208c40c51999be6396c8c1919323323d440fb83f903fe08ac1228b78a33325646ad8d5d2332160c8c351999be63de48cbc031232b)) (q (ReplayFast.packedGroup 6 0x4f661f592231f014f5e1ab9178a7ab10cc04451f9862247e29e9d2ad089e2e929e8c0b102614f3e2c681b8a79b1c6c49b838d06e14f2e09e81411cf14f2629b80eaa78f0be45f853c581ea068a9e1c58d08e14f0626580da8efb1f4c3be42b58d020ad29dfc2fb277b1a4482c467d82de4eba177c67d05dd4eee1cb871aa7731c9c35bc6b707414ede75b81811f2545b60c9819922d94dfe224937ea76b3f340e552598cf249629d9c6e50ed54ec62b881ba811b02343b953af8dea149a35dc6bb074120e6017883900ad4eb617e8800880f101c09353ab86020af2203c40701254ea632086f30bfd108e110825d127d104e21184130f6d4e9e37d85fe815b05bc05653a5a0562092469c8d511a6008a4d9c18b02a642ac041801113654e8e1fe8472a5570e5495550178506405c03f48cd804e23329d0c713033215529cfc6870d654e760c083a71fae4b4a9acc4e306224d6482b92688e930e7436b8748a0130094804539b82c202229ccd18f10614e5e37c867494ab03ec52a503582b240d2904d0ef04ae4822970c44725c14e561298ff7241348241405393885a40da104c4e306220822441c883026d4e460228264a71f114c0238a2d07be05ec24b8542a71b10b492f538988aa4e229c5c76103814e260cb89faa70f0bfc15c53858c1e4db4105538390f618329c0c45122154dfe9b98094a633128c98c537d808201a29bdc03721954de62719358a62b42dc0e8802f01260154073838126294dde90c845a8f171e2c02a537584c204329b9c7a710f618429b8c01303c20f829b7c44107b1208641087a901294db63f0887ca6d7112c1ff936980820f8299dc5950b612246225933a80b3224402c536781f6156c0df536587f6485621e802f08be485402b5363807627629b0c0251fa1470601883f323823fba9afc03b03f607e44b7809e93a70ed44e9535da6561f129adc16b047a02029acc311028e04aa9abc43102c246e29aac0b5031204ca9a9c2fd057140260b5808080fb402403e50a78142407c0bd8251214d4d460d48a2ca69f16a43848612a69b157421c8460a6970ee41da864ea6931b644d053479062291609183ce862f01d427f831714894a662219298a68b16345a7534387ea4b0696092e8a6571f7c10753098866090c043525f8ae64c22911c403004a112c92f932a84133f648078129041205ec911534187ee0f3294cc8171fb600dc94c8093092e4ae299fc26104be04344b781bea67b112c2bf933b87fa11b21ecc03107b14ce62b6846c901b04ec4065337879a211c2895335814206fc021804513614cce0918fcaa663204c2ab85dca65f162c239532983ca4ca42d9532d831628b2995c42d07fe11b2994c65b09294c9e207846ca64b011c355c3c50d5549263798410a42310bc9244783832e28b224cc42f24210416176878281d703ac24c40fd820a0b1407e42ef85de1a6a6f9c42d237101260248df2a647037c990c68b263f0c0482c523b82c248ea98ec44b089a12aa98dc70b0c194c6627784510a9d4c5e1fb802f087a1e4c3cb8fdb0f1e0254049805725e6039c1c081d1262b0bdc7f15313803a002c07048af915e01e2988c04708a60f7a95ec44325794c3e3f48a22948b291409b530d87ee1172985c70d0a9d2e6615881f517314c26226846ca60f10ec982c62908bd4c0e8078208a60313d42c19264a52b4a540ff52ff864a2b8297ec44325314bee21e845ca5db02ac1d352e1830242fa96ec14925b308d403f4c0d889e02825f9c16d010d2fc633d869a97af152c318c3990e350d0e31a86311eb10cc619e8343066231325a5cbf1065a2d1c1918b4a865b2fc4193832d17e52ed65eb8bb90b762ed25fec02f0f16015a5fdc0ab25c204aa5fcc2a717fa30345fc8335168d2fc65a48bf106722fea606cbfd065e0cb45a84bfd85520a9c5fe8bf1068e2d225facbf525da4b625facbf5044e4b725fad2db1ca91a0e3418c0d0d022fd2341c6830cfe2fe297cc16f06e14bde10e92f5a5ea30145fc832317f94bd697a8bfb065e2fca97ac32906762fc296fc0ed034543de87b92f281ab035496f52f387ee0152978c16f0dea1492977c1f1179d4bb611992da9fa73f647ed84471fa54bae0f881cd85620732974c3f5079d2e7692e8b9d037d4b9e1e78ffb03994b9601780371b414b8e0798022a5c31f0c3cc807ea5bf1a5c15f52dd846e392a96dc22b046a3d5a96cc22d04523982078c0f100454b5e29a8498a5ab166442a52d3806e110c04c52d1887a117a960c8bb08bd49de93b845e992b4b0464a4c9b8466023a5ebc5c90b7e326a2e3c5bd0b8e172c5eb408f811e0f32967c43708bd4b360178056a59705244a952c9a01a3872963c0ab258b356c961cfd7074d4b0696092c30b962f42961ccbd2583171c2e68bce992b2ecc64985c919294afe004800501f14af621f8ed087b712ac1ed84dca57710ec3bd52b982f6154295bc04102364ad60128066a333052c8cc90090a294ace0919166a10f0f0484352b189620f7a295c03707b11496292840f0a554abe1ca8264a55b10b404152ab80ce01a40ec810aa55300942fd52a7889e11b2952c70b0a894a8e0bb823d010d4a860048082a53f209c405529d876a0a7294dc15720894a6601b83d6a52f13ec0c78550a52b113c4ec828924c54a4e36c8518a263138c8985291908e) (q (ReplayFast.packedGroup 6 0x23345258efd1f0e3e3a051ca551f1201bc6fd80a31cc63e04020844b07fe292c7c788cd1dfa120c0a5858d08da10ac7ca923ba1020f42916c42b27d9474e01b91d29f03468c7c05227a6f6461e40c812320e13d6685192af26c500d601a90d694ab0fd452a4d6b8b5a218a52ac0a31cc625e6805917c814725e40378dfb0146100c7c440a392f201bc6fd80a3086e2952051c0a31062048c5238978814725e41f3845f00de37ec6b58f592552028a6b5c3e72609359e22583de92f3359c6b589791f1201bc6fd80251be64aac75b922326c2046c2c6806d08e60a449ed4979a30e25e4798806f1bf600946b58d67245a3adc913817b276e15dc08d81bf00da019c1819093210a3d641c4825315a548b60378dfb245700944b4c03b12d1489e0378dfb004a461c21e91dd1f0200dc91380931eb23f6c954882f27f63e52913c43d230e00dc0498fdb105e4c128c3d18707ea02fa8d9c2572589461e03793d91bf525e60a989792475400e1f483ce94ab10047c0497980de37ec01289b287f747ac41843438266060e20b80a0811b1f443ed406f811a398c1a18f95086640dc77e806f1d6e00bc0c1813b02a63cc405583fb1f264b0c9f343fb87f63e240378eb7089a15ec8c343fb811a398c1a18f95086640dc77e806f1d6e060c0a98f3101560fec7c7802f09061e563ca934080df023473183431f2a10cc81b8efd07f63e3c241806f017e0fdc9a0881520561e4441989ef1f261e0c9128f81000a3fc49f8808480df0fe41fd8f8f011a398c4bc81531e62113c1a18f95086640dc77e9167101620547ec8791226205ec050800500dd25e61a18f95011a398c21990ed010e46cc7ac43fb811a398c1a18f95086601340b6923307f63d6475b81ef13ca446c00289791f12161c227929508e217c455d4979811a398c1a18f952236084c9198f5907ee48121a1c08d1cc6400c05f83f706863adc4bc8f8f27123e4c21c83cf205620cc9fd4979811a398c1a18eb712f235ac6b38a550902120c77e8029206e0594089840b0372070406f80dd0322065417d80111fba0f0a52ac3431d6e25e480180bf07ee4d0440a902b0f2220cc91389ef1f26065c9128a550371489e80180bf2682202c0468e6302a63cc427192ba8687400c05f83f7011a398c21e834302da054c0b28f8f1e623bf4856c4e3274a459a4bcd003017e0fdc0468e630ab642b475b8343027605b40b28f8f1dfa120c4bc50ad8ab6400c05f83f7215a28b47c090f7886e4d1c22e50ad8ab6400c05f83f7032e062c7c98f31087213a490c845ca007163487b808d1cc610b42369003006242b2801c08d1cc643dc8018fcaa30f0234731842d08da0f9c9c98efd005e4f8c7c79167200720543c89002a1ef02347318435089e113475b8f93005e060c0a992531e6102361fc808c9fff11148fd4bf388563ffa046c08d1f1216345f950ad87fa3e025f9c08d1f122fcc21591811d6e113c238864323623d625f9d08d1f29047e0179088811b4d1c6b58d67011a00bc0188eb71f022fcc7c9843908ba117c2ad855d1f1e047c79884e90c763d648c3813b213342b403c4bf3811a00bc9138eb693df10e42ae845c84f34c5c03d411f82ae35ac6b39099260e3d62046c3cf102a280c03d808d1dfa44947c7811f087a10e421b8eb71f263e04251897c823f44947c7845f17e6028e3168f94811b0f3c40a879100ae280c03d880b1fb641f409d8d6b1ace047c7c9843908ba117c2ae82791f1e3d640518eb7011a024c798817b13dd047e1e78815140641f409d811f1f1e49d49fb8f31081e48aa08fd0f7079e03ec83e813b101615c4277922d1e62023475b8197037102367ed843d216e024c08f808ca80708644ca540187f22a2a9ffc427144f0f1c51353fd844e48d68a9807a8f3b0fe43ce406fa02601bc7c0479d83ee1e72809c3fd20253de60b084f5085a01c422792ad112f00240068f7882e710c40b980b109ea225c91a497987ee4d04408902b200e20cc4bc510b84aa1f9e0e482810fa21f9a862c4510946442c8628552a7f7186c22f53f989c210fc3bd50df89fe029486f93d0a33b0fcc8ce53f7a06e398c03c81451e624fd627d922ca7e73f6c7fb53f184823d629f7c44b08dd4fb6321846ea6cb07d49b2523b83063ada6b4c4312475060e0c183fb1bf5060e6b480bf03060f9c01283e91f024776020896887f735a405f83fb030535a60c18df307f237ea0c1c3431f124e4c9568df31dfa00246fd802f27c63e3c8b3880b1fb61dcc0c180ab1f2646ac7984343887a35a47ac83431f2a10cc8dc8dfb03de0854017910300ad0d0e129843d0686117c41887d923b935a68768f9504420f3c409880b2056155c3bd88330bc6137c22e86d10ab614147c784310a4d359626f8824830700bc29693e71e62060c3c6904f02460f348b384811dfa054408980b101ba00a48be8e6283071384223802f012a024c0c183811aca35a402b805505ee07443f587b3274a459c07f53eb81521dd2801c42d08da0f9c80153e9894613529f3c08b1f264edc9f2c44701252fce1098bf3043e398a5f9c42f17e502260148088a207440c3c653e395f246046fd53e1889a11c29efc58d08e54406270910087df0fbc86553dd8c2e177a9edcf59027610b47c0939302a63bf479880ab24be3e4c129939ca55700ec85192ab26c5) (ReplayFast.packedGroup 6 0x20bc4ab4825832e4e243c18577244a50cc7b78f61000a01144d982651e460e5c2718553104a125c40d9454a9eb0ee4a79c4c903810d0e00280090316054c1a14d1f9a3e4c1aa78c0050c52407aa77c7d9294553b627184830282145250ac58f142918a612891cc87f7535431483fb29cf186c110902ea9c7168458443fb9bda422c0128af91ee625a47b7855d09c21004a2b83fb1ec118a6a7194b329da380c3c1843b0c523854a7394eb1c2153b6845802515f225a431d84011f4a3e84a75d34712ad53a635386a30aa5539e4f2911b0012084ca698ddf09d2539612a90fea9c70f4ca7184050c76192c57d54e38076046c012806503d6538610a91eca9ab0fd4a6a54df904621caa6ad4d51caa537621d8f80a9b710e496054d9a74a0f3aa6bc16901b953564289204a49f138c6cd521989c248644f749578872493a3a6c74d12ad534e0c5929a8983059c1d982b70382130406f54d1a856533e35084da9a0b3414681896ea77b4ef406f54cd87120992a65c3cf299340b42f154c78da214924ffcfeb13fe0a0aa62c4410ef5530e1c6871aa98340ac419930c8413051c10454bf90163f2aa5ec4391f01348609f8a6c9a3f4ccc41844859a42347c2428edea9771bb4290520789de481aa5cc04709460f92141c255042e0a0aa5bc4371f0152d63828768a39b4734a5154b3a9320f3aa58c215240952be12894a2a95b204c8fcc5570bc9417627491f8824b417409244cf899e1324290514790220ac40559146a95713a4a54c0ab23f12c360b8808082132c442e18b0c815f009c08480af01b9529e07682e4a94b094450854a38442082aa50c38f04c9527e2a6876aa8d7114ca35544388aa067ca218138a93b0fe4705549b87f2379aa3ec3f528f9526640994978aae43c2a4ac25124c1524e1f58d6c8ab307243ea85e28973156425c8554a9230954308548f8c3a4722a46cde707da3d6a0b9c48f02e54e6e218939a94fb08b453e548b81f6137253eca7d2905284610d8a10a913514443247e590ce1f92a43c4f50269521625685289423082c50890f0a90708b42ef52af945a4abc930548184aa183aa3fc3eb07f237f2a3ec3eb1cc951ee7398e4f28f3088480887d51fd141860ac93d09103011c1f083df1102092237cd4770a461be483054778a4e149424690609f0713d47c1547584c202941c5829ca8e70f1420288caa8e30ed41b9546f881e10842ff4fdd808a3f72a36c047145a06447ee546b8d4a1a9c02383e4a8d3062c09a528789064a1c8b354678802518a890c14302923702822c18b09ea055c82281350022518489054658286504e188941300fd518e08d945ea8c309840ca809ea8bf0184036545d89c613846ee4a65a2ce299489854218aba158c70b51db8aba158c6c85157847e1bec2084035806a459a08ad20d08bd03c6030926104c2097c5168453078a00ec03980272842336c4d1811522ae50ac35283e480c349841308a2d08a600ec0fd80f100c20f841ef866701ea3f1a078c1fb24c2098412f8a2d08a60f1401d80731346476ca1583e50d4a0784078545b847e4e9a8c1c42f2305516621785f908421482a0dc40b2835515e21d862108b551562209278a8a710e4a28c4e90ef5513e0189414a89b138c2708f3ca8970ab41548136a893202409b530587ea4c12a23c56108b951160ab818b208a510e00880a0a8830f9ca1fc58d254d50f637d842b02c613d42bf8526a87700ec4665439879a118e45d8462a86f103c2108600a86b112c931543388aa065c052543188161064300542f82aa0c7aa16c6590cd2168a8a2c96f228950ae35380f505c950a61b6812d06e5509e14d829d06060802a12c42f0df605bc4605091888a4242a11c56121ed332e2d6861f0e16332a078c03b00e62a6c03080f0a843042466d53a1889e4e82a0fc61f279b1c2c58a53a1880648b29a4c23b2691494e223925291030094440493f844224fa881c21522054d6645993cca637085c9ac4331888a4c6a196c33106592fee09e8bfaa2d308648b44fbf8c3a3efa438c44110e128362168a0ca3eb15f49d04bb5843647d22e3c5c7176949ee013927aa7730c249375031843640c252ac43314a91aee1bd93b88a57110c295437f86fe1aea978c58925e14a8e21892a2a83b10b404350cd8282433291cc43124714efe1ae93be81ab0bfc06a40d18d220342a0dc4190bfd5066017877296372c6457a873916354e9e21793a6a82f0ed4150541587d6432aa09d32b0f3529a60ae8a68a82315fc239540f889a2fcaa06c44d0af62fcaa05c44b07fe11baa04c4f502ae149a3ccc7c30f3201e2a03c38904d550161fa83cf117649429fdc8650bc54fde22583ff24594fc610f90fea7df1ddc3d152858abe4a129f6c55f25494f9e1fe93eea7c7095c4df53db82a206349e8838703754f661d981c0a76f1a542ce534387fe2332961c3f525774d1c4f75295804e043c85a516390160f3a7cac18d075a06f27c9c44b07fe292a7c7d1c700f516562ca8fc09f13160c08d89d29d5f10047574f818c5a4d0a406c3cd101a01e2798c02902ca020277ec4290afe4a9a75bc4ef22c5398e45d845a862b055418a818d026137ee0c784fb02aa04ca52ac2430109028e214933c80df29547c4806f1bf6100c0378dfb01463adc01d8a551f1248947c9927f1e6213a4851817b089e))))) (q (q (q (ReplayFast.packedGroup 6 0x202c406447f890e11faad7c63700dd56b6277909eab57048c84455a9885213d43dbc48f0f6d569e1fe93e8ab4b059cac25367a2ce204480387af0906299405594ed02f64d9c06555a390361f6a6b3c57f17e50ffe02083ff1acd56860b783b5047e1bec1b99157275a505a7f1c43724cd078e0ef81e305c903262c68bf2809f0714000804f01910a6614c82cf1fc5562e217946f2b16149aacfc223017d56760a48f8cab373bec0a78f10aa8f05ecaa3559988065042acbc6432b294d0e0209342ab2b16342018472ab271acc26e446b889611aaa9dc44d0ada54ea7f1c2cd04d90bde17b802f216e024c0e88fe2a843508470785611c254156277816920a901f60a7807d2b1d56460b383b50381563e36b8a18a7d315dc9f4558d8de216243b65249847e49224a7c5730896253a7f1c0e707023f8aac5c13b20f9406e2b6901aab1302c40a880daab0f110c2238f7cab0b0ed4464446388c60f3aac1c6fb085e1802869d0d310253abe0208eaeab033f5410654f9855a53e2abfc3b7054155f618f836ca6fb0ffc9be557b8806497a968c83125a155e624088aaaaef191443f55759fbe181c295446b87fa11aaab9c3b7053155c61db829caadf55bc7ce83ed1c1955be1f483f71c09524e1fa9492aadb0fac702556ba94602340e454b58cae198435194b4aad305540db5567829e050c79d55658c2e40baab1d56328894386880814f21c1558e20590448faf1f5c10555618782191414e555d87fa0f8245dc8bb2ab94906a1982610aee065ca749225008a1154086914507764902aafc619279955762b0845aaab7063c84f555984ba4242aabc6d3137132ae6558cc10e8a320aaaac6d11371554e223877aaaa30fe4706486d87a221b4409554f8562072a009c17b1f0d002e009800b00cd449e274912723515536369910110ca1772aa5c70b26fd552624086d12a7d551e12892d2aa8b1b44aa148c98b1a23222eec6190bb9550e2c384290a4d550630b85dc8f1700bc3c5553f8b064e629dec11302d2123c9de9514aa7b13846fb544980125122a9dc4ef253154e62bd8472a95b52b41e755378c3240baa9ac14900fd54ce24090b4aa631a84351876eaa5f268c085552d887a0452a95c227205d436e11390db27b903b607681c0aa53012435540ed81da06f2a93c645265d549630b90aeaa4710f47c055219026202c40a85570ef6280c2f1850900fd547e12e9149a29201ea824c10f20914d260a79348aa3b492c0dd53038622050c98190e0aa37413c091880ca9fb10542068470a937120c8e390d6a55714844a2c48d1289058e27a81630a4d3d4601392aa915710a42b68f5087f715c44f9417582ea14920eec3fb115607747b4822729fa22ac0ee83fb2a363ba4023900d07ce2334a4d551ba9fa22ac0ee83fb08a6011c80683e729361aac4f38f6702f6062ca8cd0c11e3953f645581dd1ed20fec11388ab03ba3d6ca7e83faaa2f3c244248edc83bb0feca6281dca93b163c3b6548782ae521a949c48309c24a4a0eec8ab07f60774a4e91b0aa2b160c2478524aa270e1c1a88808aa2305a4292550f8226160c0b4852503764efc06f550d82ae13d4a3454d78226123ca6b550b82961b4c4d055059e7643047d54881887e51420eec8ab211654148548401145a062c08d806d08a600ec1f081dd03fa0b2c2d08a2d02f6114c1fd88812a1608cc565550b9f623c2c79f8219218154261f58efeaa0b0feca8282330b4201dca83c249159554164558f9b07f6540e1f591b0aa0321bca7fca03217953f61f5900ca9f30a9c07054c5a17a5236a4b879a89cf139c3bd52bf894a4afa455c3f5115551ee2c181b8a767045c24784dca59f3b9c09e8f1aa41b4834967539982de14924d9c3b9276519969cc845e89b3195c33286a1092a1362455c3fb00ee21448064847a31a22ac98243fb9366211c1f383fb245651ec957948c9f0f138c7c34fff89d23ffaa3dd47928f54abe023845307c249840f292aea8f7211c1f389b324560feca4e42b7856e037a4d9c3fb28f50d0e1a189b290931114a28484787f6212442394c529f20d0ca8054f9a98a211c42483fb13665402a62c84707f65314002922529f9531642494ff145a211c1fd89e529f2138ca598f5b079e531440554ff908e0fec0c594ff2a0352cc78e54ff832e211c1fd94fda9663d9ca7dc4451a3d53e6a598f64a9ef0c4493451338c2a29f2423c84907f644cc00280250686382c79f94f702f602842058417108e3eb488d858302da149c0de8361048d53de1fd884922660d0c79f80291e163da45328fad2236536610982552406082a899c3fb109226cc4f28f3f1f5a138ca6c8a2d22660944a7b4847945a3e6c91280a11f62102c42354f787f63e6c2208f690c4616b48fd5133945a3e6ca19809f014a3ec401d840b1c16211e81b8f0b108e29948b38537226553661fd884913ca3eb44d98f3f09c63da40bd819714ca3ec478581650102084c22294e4a9ab11540cb80a6a8ab1114a2894bea26744cca2a484987f639cca598e4e87f70fd41fd4825a9da212489843fba9aa20941fd54538c3640ba68fc4e929b12096a738d1f1049211e8b3884729d93dce0bd8a2c904b10ec4128f730c4253dc01483431dde3c8ca29880b105e4d048b3845b09023dbc2b0911b1eee4bc412354f7936627947918f6f28a6) (ReplayFast.packedGroup 6 0xa6c73c41f39ce607cc732428ba202202a04eca4510e500e601c828b013a0f9c915428b804a00ec9b08df326c6428c14381a500c9027601c8343004a4d6c845809d079e202c1109453017e570ca8b409d80720d0c012935b15f2422c030809d017e3c2c7d88fad1e7e04fc12cc44509c252a204ec03b28c200e4012807304b2097c04e825f004a4d6c57c803b28c2422c03087ed03f60a341458287010a102c4d591450d4235d46c494b523b643da12cc03906862be401d9461004a01840398603203e027c09d81a7082a1fb40c889a303f607e49af810b1b124d9c69c410b9a4a348c17240b58b5a2c1a04ec3c528d654bca2f40398076518401c809d26c6094412f810a813b00e408a946728f900e68458061022a00e49b1927f04a202d4a7d809c8073422c08a825928ce2944a7382210071096e110956484b3422c03081151ce6341c71b8d091cfa10ec1e78621101640ac7ec883328ae511c4ab855b1d0239e4874811b247e571c0bd8e4702760962085c10b04b60f9c03684e783d60ace110956a84b74d8c130825f04b64e5c9b5425ba6c6097c130810b022a30641f58617044238bc87a8e668217018408a8d071a120fac735810b28bd07ce2d6861710c502d68e68e7c813b47347234061a742422c954811500c203c48f78a5103d602d4159803b119a0f043b4406183e602d408a92a900c251f48458a5103f207ac01d9461056643a404e819114ba096cabf42b399fe51f467a8d1f09ce39a204ec115255207e40fd86410782163c8749531013a25bcab882b32afd02d60fc81fb007651840c580a1013e0a1c1468d05229a506c15680b50d1a0b9424cc6630b4507ce01d946121164aa408a849913ce05ec0c5946702362a1467d8a5103e533eea6895cc8933114c01d87ed00123414542811b086a518484592a9022a33ec12f809f093205ec0f94c678562319a0f9d47d19fe33d468f8e3514ca39dc7c481f32b3533ee01d87ed001233ec682c419082e102c01d94610316027c09c95c1285a1b0ca1882890bf133ee2298115255251f421a908b19fe33ec128809d21d2188467a8d1f1cd216b486983ce99ff51f47328e711c8222048b14cfba552422c01d946102362a1424c809f02f6045467a8d1f1c6a341453283bb1cee0a5c7c482132b3533d671f8e452846392224cc641078255c424c47f38156164e09f905c89cf16b443184e58c42187c73a425b84264aa432084e70516139412d82b31535139e320821329a20a8412d82b30779139692486f3275a50b4abe42b3843a33ca12dc21d19e907ce10e8e5e83db03c408a947c807333ec7188cff1cca39c489783cf23da16b40f680391026202c7fe81f30b261f7c273877b0566082c272825b0fe5566eae18e5ea8bf1004a2f44d9a70e01b208ac21f022a4d8c12884d90fad53e66098b7d0b8630527a8c5ff082217542d14f2b827a3caa731c4031ea130662018efc822b087c60c811497f33e249de4115843e045214dc55d21ed045626c908d02360a6c08a95b72116519c528900b00fe04ecacd83b503821884731429b843e160c08d95d11f12558c03b811b022a09342c1908b28ce294401d946109b242341dd83c10c8e0a6c128825f2b962fe4a7c8d38993b04ec84b4bf9837206444b790690cbe358c37f8bf885370f041dd803b28c2407c04f829b0322069c0fc90691939566eacd814b2b3953e698190ff09d23e4208ac115043e30668f781eb09b247b23b4d1ef03f207ec08780270076518484586410b1e43a4a98916112de131ca7c4115843e519cadf803b28c2422c26c81152b920ed411f8f890ed21c6cae980351dfe3c2460c8f0caba73ebc7d58f9718331c2c2d68c1726763062ae4c11509b200ec05f95d3079e20548f68a0303d601fc3f6814f02860024ae455d389b202fc0a49096aad3062cab448bb879e18dc45d55d18382572e09d807f0f2e40acae54e638ab6398c1e747698c821da2ae7c4d709e212aaae6c6410782126208ac4d92116519c5288114a1d3046c2c790e892471974491451b8d4e135a24cc58f038245840bc851b098e1262ae5c4d9079d572678394d31db9571e1e08589038120de41b8143029e3b7aae2c70b16091da63799249285a1c743b684cd0ed1534611f94d0aae308fc3209570a423123c90855c385623ff208ac621022956fe10f95beab8304e40998155063556fe26c8a852aff07ac8f653978d4a4e5aa68c6412afd1f5e3eb83cea8c71bec0b153978cce042a374c6e9272d503e1a88136a0d31984834533f8dfe196c2ec4c9d882e102c84d89f10a4d13661f380770076436ca308c9d281e0fd41f594631f3635b46b784d902362a149af858303f607e414581bf29a24cfa26cca8503f207ec4b48009023600ec466946109b2028404f840b082e10641468287051617fc0db88092b7b04e40bc540f9f12087c64e83e7007623341fa83eb28c63e5ca4d8efe89b325bca1584d8993b0f9c01d88cd21b6428c227922d24fe05ec525946307d63c0c7d08f871e6d32662bc940e8917122c05980dc976f171c64e8c990b862eda48ec42f123944868908dd5027a3712addca450f4156e60b386fb2a2956de7d680351e1506860d08143029e3d120d0cf2f028a3e32024c3fd09f6253c35581a1009156d60b388c8ab67070c2e9553b885254ec2b687932b63)) (q (ReplayFast.packedGroup 6 0x84cab24f2d976a0bda77cc2f70c720bdc0f88ab50426442a55aca971cbe0bdc13793611bee07fc55a4ad3895a4c4254bc2f704320bdc5698df707f22a2c7c881f700f61e5c3c78ff100ae4b347be802d1d66112c1fe8a9700de18e47c2899495a7100c4c782f704c61634953846d1d66112c12b8f7d07d62b4a551c4190bf12a5e31f858b24a9263e17b842d0856397c7c8823320220bdc2168e5f085654047c847818736263a17bcf5515463acc17b8e5f27263be454b8f8b090642247c890ed02a63cb495480ab0f0237da844c2f71cbe4e4c77c8a971f16120c5518eb320770f4440987df19b708848714aa385ee397c9c98ef9152e3e2c1a180391e5a37dc055848322823df40098a2c85ef0bdc2278cda85ef3acc54b8f8b19b6112c7be803721b63e44321959505ee2a8ca0a4cdb8b1a42225f0c3e722492a5e81d8df715f2397c5f08a971ea92f8666d8ef9207637dc57c8e5f17c23cb409e9168a077465c81d4cdba79e3acc66d92671bed336e22792630b0e336a933d3cf1d66113c93186152726397c9338f5523ee4fcc7be52438902490a66dc10f26c6336c82483032b954fce930825128054f3e22493931cbe05a42c3848f2136499c7aa93cf147237da9e7c02f231a4fcc3c952678b0e422686d8bf31f2140ce2249032a077028c7be4d6187ce156c2364be182ae10a46b08e5f255a021c0048be09ac3055c6b08df7204a3acc27a903b07ce0fb4525844b1ef940ee01785870852546c84480a32b0d409622794449ac310a427a85870a46550c9aa8f930806046c243847300da357e255902509b52a5e86d95971f210bde6fb8503028a052c7968ef9152e02fc83888150f223cb403b813b07da00c417b844300aa40ec07d818b279d0bde79683ed0062202c40a8fdb0f22015402b80fb00ee04ec6af8d6105ee1634914903a952f140c03b93f51bee054421b81132b5640ec54b92670ab648a2ad5c3ed2b564d1c97d55ab886e0fb4018855b0a1a56ac1f483cc816b219c0918823016a5502af0c6d30db201baaefc13b1be5444e0049112abbb043c0b381b6abb7053c96c50c7a6f6431caecc6170b5a110430755d7872e24d296dc23925b54b7e1ca92deabab0fac01a438987120e540df55cda65240f4669d32919a5322e645903d26525732645c7290e621c8c64555d1872a09aa669c73d19a54ca63a1872d265157363948721190d4ca639c8cd0851b0e54a1542638236100c2c6806d2ba20b4418484dd09b611ec98e8a4b04c6422c01d88cd09564ca41f042638b1a100c08d806d08e60a340ec95cd04c5471e8e3807eaba70fac53255d18236100c036858d2b9611caae6c389072a4d12ae5c28d24dd5726219946297c313d494d81372a8606345f055c3805e4c5402b524d80964932a72c4f502ba148a9dfc1e5249929663788a58a673412c0b49517277e5452949c14d25254526119825322911ffea1685f882bf057c3ff4e3d808a52840524b59889a4ce25abc19f0aa92d5608993e896970854a72432d96960cb45ac8b55064a2d5a5acc33706562d6263fce3d2b8631fc3988cb4ab871cbc3a38c8c9c7b1d0c3a08729190138b672e8e2d028238f2ae0c72115e556fe2ea859aa563131c9585305a68e4c12abbc44f2aed56de80f8395014156760b291b8a8db114ca365449885a4f82079c47d01e602e27cac16109ea10c42c189df0a4e3e54a2453af8b024ebaacdc44f08e14f9601793e4aaff103c9e1557d8fc2083aab8c8652ad7403c107553d808e114c1f0551782d2044ca8b41278f7e049aa97c2a7055a1c5a800c0272001545e24780dea9f71bec9cc545f83ea517aa73c433206d52d61fa94b0a95305ac98454858432547a888d1112319483610c920ca8cf00e40ee546587ee25e21b5c2a9054e08f41b5546382a646e2a23c2a9054e08fca23520d8c764832a2fc1f119b90dae1da836aa8b30aa4156818b02aa04c2a2bc25314f92ad60f7821515692b865708ae9065e2bca155c0710555514e1db87048557009415554478de60db2a21c2232a3d44463cb902b25d1418e1fb906285570aac15683c522214ed627d9442a75b090c9ea53a189ea512a9cbc22328c9438611190e0a70754f46fa536f80fe1e6c2ab93dc8f7b1ef4898535fa90a149a926c5970b6511fe250847ea47f4e0c40f41ed805207b223fc0b708fd476e20c856b093e24e2895d12b00a947563789458a36f10bca31519d8f26205ca27514b90f60cc2897c0ab06221ddc3ed820ea1ef087471a50d38c2a41761f685ad03ea341271ac311041d348e01884412339177636985dc9a3f0fac8464897886201cc8ea84f502c2225a682d24d26dd01661f9803103ea01648654cff844200c41f986170123432c04885de99f71a441604cf58b5a4e125fcc21f22952c3620b813894bb050c96c49cfa36e273a4d5c6412b19255e10f90c08ed34eb41b94629a1823cca301c5cb03910a6e33586fe83e713a409f831101e308749ae8a6c80c3052415893b500fd00e601c80f100c107b611e8b0c822b08840e440f1804e47bc0b28603050e020205ac5070795018601c803b00c202d41f388cc816b07b4314936280c300e407881ed26c6097c2db80610b42045405a8e6a83db00e40788061022a07b48f781eb03e600e48f781fb01e22fe4030908b03da0454a738e6b1cfa) (q (ReplayFast.packedGroup 6 0x55c27a954307f2254c047814900de1bec8af40b7815604f482383cc80671de46f790ab1ee200cc22780a324c6434c7b14033a1563dc43bc8def1ed6077449c8f75087200cc72b816d06863c9498480ab0b2601ba019cf6b21563dc43bc8def12723dd421c81dd085e0fdc2c18033082e114ca8d8f63103220c493c930d0a5e20b43bd8a032b6100ce7b587791bde42ac7b881dd07ee35540198d59016e3c9409e907c816f10bc2c184f529a648f400f80b7091a3ca249cc1dd085e3dac1fb8583006613bc22a897d271224e424b8e571ec6546c018843710320f5a49cc3c50946109c2eb89388ef342ac7b887791e4a055c60c8eab0316472e08d947a983330647b583f521563dc457c8e5718323dac3bc8f250b06548c7bb842f236e48f403784812595357e7c08f768ef342ac7b88af91cae30647b5813d0ef23aac03c87931fa63dd4994900a8ef330647b583f521163dd48558f7101562be472b813d1abe05ec32a87790f81357e2c1811b15f2395c0dc816f00de402c96c4c19a1563dc46af8c191eea113451c4d5fa1563e4c7b84c19a56e472c7ec852d21563dc460c8eab1abe4bb47924d5fa1563dc42bf8403085213d40ab811b247a11cc293935500da121c6af52b7a1563dc4214813b1be6395c0a4813d0b0e01bc792816309ea100c08d81c12226503a944c3eb0799472e40590ab1ee23e4c8388f62a157120c8558f75279e395c8e5802525123dac6f9813b259a05ac792806f01564adc3e087ad0562033295bc0ab22620e9c0bd90a31d554a268558f750aba472ca0193cf1cae4a241f492b71ec54a268e590ab1eea4f3c72b84e10906459c944946d1015472e8558f75090637bc8e58f6b08721574a609340a39742ac7ba9403279e395c2168def09c2472c8b3880b1022401ca0c94ed10063c92a0cc55b08da10d43bd51cb87da499c7b150aba8fe472c7b5842d24be5064aef90aaa397472ca22c3f7265237ba8e5d167101651142ad9447239637baa23d0ab023604ec0a081b9031e3c92a22d167205620cc408900729da3c941a192fb1d5542aea3f9447271a3dac994947f004a15dc08d9113288a3c940c790aaa88f51fc1f385770236511aa3fd3cf1cad500e1f391671016120ca018def28fe052ca368e56a8ff13841f392890aba100c7b5546d89c204ec6f98f6b08721deaa01c3e709c2459c405940328da050479283432aa63aaaa36d40309c20f9c8b3880b102e120c944855d1ed60ff47b18803006210fc1eb8f250a6e2992a0ccdef28060f9c8b3880b2397472c09d81411e4a063c27d834302663aac0549418a397459c40a879110221ebc24191cb01f615dca23d445223a3c92a22d1671022401c3d7880b1fb2120c27180ab14ca29b428c80cd02f60cbc0dc816b00dd500e1f391251cad4ca61f49328a79f052c241912507ea0fac7b58f630b1a2244215923b1eed4ee62468eb68b2f165c2ec5329a3b23d8a044c4330486022290ac147228f459c2419146a2bf089c7bb480383ea200c1fc8433085a3ddc0ee8f6b1d5618b490a480387f2054c043821323d91b7e0fa81148dbb15442a984f92bad1a4e34984950cde40e2143c28727710a360ec828c8ca71b7432986de87530e5c8af43a587520b0c1d243a385d2200c1d1503d991640f49948c88a4ab088402d524980b608b496d8e4aa34f18548d395aea437011ca6a4f858b1e3e12645c709191529662178a589f2b4a8c7ca519b87d655928a5c48f2a1d430e1fa947ea14f51aca364fbf88923efa7c6c57124353dfe10a8fea86d705ac1b54f578162430a5acc42916b113f61db944688ff13f423f4eb58c824922730c1692a293606a028d809bf311148534d63a336513a40fd44f0b5a452c40f405ba80a02fc92a805a8ba3084c0fa91ec80b7501405f8eb500b63d5c77e8f8d007237e46b1858d2482549c17b806f0abe0fe457b405b9d6a501405f93cf280a02fc75a85d10b1a4a9c2168e6108e618542278a4b03ee47dc7bf953d145a16a40c581a100b51746a0280bf08060ff46fc91f71efd016e03c83f90f361e5c4a9877f0f1e12042e8805b0d52522a9f9c6c5084d4f3e6fc939d84c64d8a75ad405017e3ad492ac3fd1efe100c8cb8df89df70f9c4bc4eb5a4aa3dfca0280bf1d6a10a47c6842d1cc23bec9098df8a60b0fe48924efba80a02fc9a18d5d1df54956a0280bf1d6a10b492a4eb5a80a02fc75a8f7f24cf16344484eb59d6a49567308f2f87d625e275aceb524aa3dfc93382f7260a37e48dc813b279e3e349ab880f1e5e3bec055825d27394f3e75a92551efe499c17b84e1280a02fc9828df926c2084c221825d21fd4c16a0280bf0b1a434c23952cd82a64ab2933d40524be02fa92ad405017e112c23694050b1a02fa0c1c03b0316060c8bd521b89de499285ac029216946168ec82f6a21705ec94d5089887a00bc90d930ca02314dc17b4ff184a6111c87f4f918af651227c5d11321a13e161df91849efb16341fe842d254d3cb678c80391d293be61e0949c9d670f9c5424e5f887a2ad61fa9304952f1904378946f14b10bde17b898fa80a02fa17bc98f05ee3be40378a971f2218fc55a846f07ce52c26fbc62322152ad654b8f911df201bc31f82f704de113c759826704ba188c56c4a97952e3cb46fb4a97952e397c55a83eb24463df255acab51eab) (ReplayFast.packedGroup 6 0x3e02457c8af0aba422c17b48af829622bc82ac437087246147a74fed88760fa48928f53085e3fb409d813d1e3213d4a8d8a59106201bc312906a9fdb0fa483e482fa0aa02fc1f49055017e3c64417848112a605147f65055a3463a7c201943a905f3c64417878b8f163d4a417c42f2a22415437882f7284601ba3b9ce4b07f23a7c41782f722c600bc7ed92e127ca3c640bd929b01521dca417ce9f105e3d3c93cd27d085249e47a9527d87fa497a93cc58d0896128c94b8f1923b2378c2168e4b24a3454c93a51df9fb61dec04984df2571466622792628ba310cc2e88086a2fb07d41fc91eca21f18fc02d4fed891e3d4a417c4ef2a750fc62c3842b089e11c495383e700e6513c40c81230c7e01bc2158d451a820f34240913505ee13bc88743d9a32e378a02ac0bf1bc601541f880bf086e0fb40188fec80ab378c1ec80bf086e0fb401883d3106220bc4198123102e1e3c1e6927900aa160c240849701f6101426a4fed948a3fb23c6c56100dd0f6605f83ed1ea60f6472592bb07da449477282f727ea1e2c78c43d9817e10dc7a983ed006245f43c688191062015c1ec85bf07e145f609183cd22ce12047728165022600a49f580dca2bf3e0405f51358c3e207a887cd53115543ce2278bf288bb10f4405902b1fb6205c41991e325fa14dc22e41d783ae008a849c6c50e29402e31f846aa007120c8cc4fd7829e425a22cc1d904d504567eb80bf0876045402d85fb000a1164919922527053f5e08a805b112f17ec2198241010e00142278bf30352028208ac897085a113c11081151be24984128820b0fae403c1f38865221e11ba44bc897022a37c244bc0bf0876011c229926104a211648e683e70d560bdc9c184e9112e375208ad0711026155c3e987df1fae10b42278221294604542ef825103d61854052829f035a11c27ebd4b7017d11663bd880b017e11646f89003017d11663bd880b10462134023845324c209441e783e7264a0f8417b85a9271e11648fd4f7782824d9a7bac5890de214920fcc3f72682202c40a902b0f2220cc02b89ef05ee11742ad845f102e3f6c0fc8095012609d40bd95751e9e1dec26f909e83f34c1c74f419382362a140fd81f91eea06640c9942b299e2a6a7baca85023653a40df9093075a019c95f8a9a9ee31c4c1ca85549ed707c40fa8de89ec7162c4484f2984ba060488f4f2584ba431a0b8c64502e13bc6ab885e29d5740fc14f4e578b7e2f42544c44f151227626f7cdef179e170c65c4def8b9216ec5e64d5fa00e1f720b8c579289102260b880889ab3111c879479d805e1e723cac1150faa520a301c42d2af500ce0198ef10c063f5c30187951ab23aaa3cac0331de2180c0b2843d0c0600cc7788f8124fa3dda3c5d00b24e9180e3ca8f6b1cae357c7b8878b0c063dd403c904f106251149284d5f8f2a3dac6f7842f03ba3aac21e8d5e9bdf180c7ba80331de237bc82a483582f6156c8f188351fc537be019848f1de1354e37385e90dee4ffa3cac0331de21e547b884290c063dd4520c48f20a91e563018f751cae00cc778878b0f2a3d8c8ec83fd1bde044c9f4848112730fe44a947959cae41dc3c5c6031eea00cc778814527ea3c92301c7951ee2354c7b5855d0f163aac3018f25030244d449c8f63006642a4778460380663bc4058860302ca00a43c58eab0f2a3dc46a98f6b0aba10e4794840f2b3a37bc017930d07ee20c44198123148144d68448dee9e5300cc77890e702f61e2c75587951ee2354c7b5855d12723d8c84490a91bdd180e6a98f6b0f2a3dc472b917d0f36413c3e9883113de4d3410f86028f173ca40198ef1226a37bc0138d531ed61e547b8810f28760f9c3c549e78316279a89acd531ed61e547b8855d215710e41fb93472619354e0198ef112723d8c9a18def2726395c6a993fd1eed354e49c8f631aa63aac83dc42b1aaf0ff4a1f4d5392723d8c0198ef11aa64d0c6f74d5380663bc46a993931cad354e22380331aae354ca5f8fdb22fa1e5c3c783f92b85404e0149012a08f21243c94fd7a7263daa794ce571ab300cc778939329ce07726aac5a709b924e649c8c19901641c249cc79527f23dc2401c15103711e560198ef1091705a43bc40afaa2e123c0b48583015e122c25591de8f1700cc77889ef1062413c0919275079a54cc79247798226545c7308583209606e41ae82fb0eeb0e2c1e14593a3523f5c970452f8aee13ecaad40338ef237bc1fc8032880f44d4a2740338a5e3dac8558f71080e395c3bc8def00663aac01785931e4a02ac0b685870eea047c22180a31ec5164e2038e570ef2200c6f7452f880e395c3bc8def21563dc41fb852f1e4a164c1e684812601164e2038e5721563dc42978f2502c21de46f780331d5600bc1fb843d101620548158fdb0f2220cc04992f325f605ec07d855b037114be3bc8def00663aac01780ab0f2a1de46f783f700663aac055843d080e395c8558f7109023e347ba818125c21e2c3d080c30f7e0e9a203c7791bde00cc755802f21563dc42978f25015604f403c87931fb63f647e984071eea05ec2778571213e3d8c1f6907c8a5f1de46f780331d5642ac7b881570a5e12042c1923d085e10a47bb8f6b07ee10f483d811e8a5f42ac7b881570ef237bc0198eab0b0614bc7b583f7079a10f4091811e8a5f42ac7b887791bde)))) (q (q (ReplayFast.packedGroup 6 0x10342938494966b1b3c5134ac38e422b0a599c03728292cbe22a8932965b086c8284b2b842a3da23b9cf1127963d12286c50d0ee6143c2858b3a8a1b2ef45e4850d16852ca639b872518411dce3b98b3c817313d427880b8961f08648284ae383022092552c447224d2576215895c85c70b8c7ee41df808a077a4f7c1f51b3925f64be8145028238e24bece7b027a3c4a0efc2db05c6077a4abc40d083e18020efc07303be407a499c04501410c4e1be8312870b14e41c286b691af24cc46b8022920b00ec04f48bb807a086c02d48af8b320dfa44dc7370e4a2dba41cc2171ca920de2dc852a8f1f13d429047858f0a0dfa3c6c4330bf11e2e05f814d028e3b723bcc03d029e051c71d4773977614445e447678816103c2aa465384464c0a303c64508e1173608985938b26173441b814b1e5517362c98e2c81d714fc07545c78d421a8c3b345c58b8a2edc2e385c10b9a2f522e8c5ef0b39172e3958737198916fe2df8b0e8b8b2edc2e38cc70b8a2f6a2c9c5930b9638a40a38e328b9704fc4824593829220da2aec721179514ae92d84a9895217042e28bd089532f342e68cba8927330c660872519510f666f78cbd1cae32ea13cc5110a1e28ba12fc25f179e324c2e28cb884bf097c2df85cb1921097e5d985bd179907e61c3831a83b7076c0fc8b610a7e2da20fcc5390a6e2d920edcb35166614d459b41d7808a303208fc04504be027a02ec4bd07c212aa02ac1db03ad00f601e811f00ba0bdc02a8f53017e15748558de2823f00f46f183f9007a163408f83d9085a22447a7411f8b1a01547a9803d1bc6017417b8d431a7e392c08f81f91d3e113c13c806f079e2054501807f249210ac44d42798b1a01547a9805d05ee00f46f1855f03fe07d41e78bb110160ff440b944f1e9d07e62238839224a14ac03c411f80aa3d4c01e8de300ba0bdc09d814502963c647728113037205ec0c58e9f2b764f9202ac03d00aa392c1ec84311e9e047c99e80be823f017417b81f91d3e111c02a8e4b02da00f46f183f70b06291408f41f980aa392c01e816d1bc607e405f81dd07ee17420fcc03d00aa392c1ec8f7d1e9d015601e8de300ba0bdc0fc80bf00aa10e41fb8f4f04f23a7c0ee8a2d092605ec0c586071dc909e60fc80bf04f2016c02e82f70872457a13cc03d03f2378c05f83f700ba0bdc13c8f1909ea055c52c806f07e318942b0846284f300f46f181f9017e017417b859303023b9484484a90f1907e603b803d1bc61dcc2148587254e0ff48128f192332185401e8de31e9e0fc402d81f91dca04f484a41f982d2398482587610ef101760fc805d017d07e601e8de303f24fd478c80bb1a8634fc22b80551e9e1e0c74f843d04f23d4c98b92751c96457c81b843300b509e601e845700aa3d3c3c18e9f087a378c1fb81f90176350c69f857109de203c0b48e4b023e09e4a8d842f25b514ae3cb878f0f263f6c98a41f99dca017405f852b1d3e10f401e8de3005e15dc02a83f71e9e07e47a995ad02f656ec04941f99d3e10f401e8de3005e120c0fc452b807a01743c180551e9d017601e927907b23d3a01ec03d23b23d3c2bb811b00ba02fc201844d2af611cc036840f00be125c1f5803d21163a7c8c392fc80bf20142a7405d8a56392c01e908b1d3e47647a7844307d2017477293f50ca61e2c78c405d807a14ac725857720a900f62958e4b007a22ec74f91ef1dca046c03683e70806100405f81dd1e9e22bc02f805c917700f417b811b00da0f9c2018401017e22647a7445f8082046c83c403d807a0f9c2958e4b03d60f3c40987d3043e072202ec52b1fda392a01ec03d119a4d4c772805d08be02fa303c9571e31117e2958e4b02360fd45718c5f1549017e2c18f5280bb100c01e88cd1dca017474f927f2146113c78c817b14963e1c7a9405d8a56392c8d18f4f1f2635747a9403d80763a7c0208f4f00be017401f800505ee00f422f80bf0c0e226622e907088bf16348a184da807b017c02e803f007a010417b8497095611ec22f80bf0b1a450c26e445f80763a7c0208f4f000a14ac7258607211a4bf402d881b08be20cc4f78f528efb1df40e4452b8a563a7c84582f7245618842018f4f017e10dc44c452b95f23d4c012852b085a37cc9c992cd02763b9478c80ab2af60bdc88a83a68a5702fc21e852b05ee226657c8f53004a181c90c483180da444c8328f8a8c43046c02084012569181e1f383e923ba3d3a295c0bf0a560fa4310452b817e2be47a98621087a14ac772903727ea10cc78c805b09c6208c418861b20d514ae21e9167101640ac7ed881710663f7c295860720d520be014816527a9124e6a28d4109260bdc25488bb00dd12a63788e60892710bc0b48453078a01cc277897d0926109c25491ae8ca74fd42b8882f1f02016a310d1d91e9d117e8b18f4f08020fd421e842f1a8a350408d858315f24614725862109ba12042468487079a023c8d7902b042620cc8d3845e8c433b941fa85db0a062cac38f86f10d5a1ac415e8c5918be2cbc32988990f0e0e9459487630c422cb262cc6f10e3e0fd42ed850318c6194c44c8787074a31643b1862118c1317e06280c112a52cae1fa806f0b4e18dc2b08c5f2872031459551858b0610047308eaf27661bc448c51638b062be47258fed1dca29a44175055a3b23d3c7f6805b20aa) (ReplayFast.packedGroup 6 0x47324cac0910cbe0b2c9978788906f100ca9c47e5a80a33f22f9d0db19f9172e04895948b3f1134811452b8af64f82254c57513890fbe2dd88de840f081c1f78b790cce4daa1f7c2d70ce216e432f85a317762c1a196cc8b2b9a323a103d45f19ba0b2c16b81fd0ce2197c16a82a907f2168c5d091ed040e09945c540918122087c1f7832d0122085410e8d4087df0fbca54832d0122085467843ef865a02441f782151aa10fbe1108090865b0244196864307de12a41108d068953087c04843ef8122088419686430cbe19c42cf809104260b5c1659361040219143c482d50cda24d43338ce91b2607d42958bd108d22f4c3958bc0865b0244a02821f043a33f41b580be825f08e41128cf281231f940489405025e36043208d850596197c3c482d50cda24d4333832d017e08fc41b80390b960b5c10081f516fe2e1c5c1860b0e5a2dd41478b76865b0c840978091280a20dc01c85cb0ce20b5c165832d0b720fbc2f984a9040207d42d68a1d16fe2f641498aca8be704bc0489405106e00e42e5861505ae0b2c6c08641040236140fa881f0b5a35f45bf828928650cb61908091106e01cc097866d0cbe0aa415383c508a64984147828925ea0cb42548d810c8217a42f98a310e0112a6336865f0c86191437f43ef812250140978d6d0c8635ca14bc4550ae2065c4f9409185aa19b409783ef0c8a24d441b82970512498414886670072024467085db0ce2197c2cf81f515122f343058bd2812304bc14b8289106e0fbc4ec802d0596197c32287890522199c2ed86150ce2167c254809087df176c3238837025e0a5c14492610cce00e4338866d0cbe0b542ce83ef20c61014a19871d192e32443058c2c852f176c097883700720b5c16589950c8e0fbc1fa83c104020a5c12887d687df04bc41b803907dd26562ed86710cbe167c165865f025e19143c488370cce00e416b820129f120de09786710cda197c16a82cb106e265432186450cce24d43c4936b15764d842cf8adb15aa304c60b8c150c161cb45f5828f18012b6e6b98f2f1a0d2aee4ca8837025e199c9b582cb0cbe19143c482d50cda24d4321828905262aec68a8d931ae616b412e8c2918921cb46234abb932a20dc333936b157609745cf44939956124c5b44ad5a33635da55dc12f05220a244ca86670c8a190c338865f0b3e2a26165865f0f122e2c62185c3187d265641b94050c2a3444224899519fa0aac6b6825d19e92656a028d1123421f7c3cd899520fe36024cad4050c2a344412e8449025e20dc9c285a905aa0b5c136865f059619043c485ad176610046b64837a80a20dc3f28d1119c633f4472d1a11faa453a3f2c12f0596199c32f86450f12190c33887e4906f5014333812f0ce2197c16b82cb07de1e242d18201106e0904a7c483785ae0b2c100865f07de1e2416a866d126a199c0978647095214aca7c956508d20a4c11e85cb1b261bfc0fa85428b97338c3218ce887df04bc322864119c654946c0427f806e0fba097c12f04fe172c930412f85aa239413f82d715b60b2c56a82d7040607c40978995157504be56a88e5025e0b2c16b820303e218fc32f87890cce20dc2f88b60906f19c416b8836932b0b2c16b88e5025e080c23483e70cbe18fc3c482d50cda24d456a85f10bde2dec5c28b291aee47a467545cb85ae0b5413245439756222c39387390e7e32d2097c12f0b96341c56a827f11ca18544ca8d7323ee150c6744995825e172c6838ad504fe239430a866726d633a4a4a89948f2b11042718d628b972b5430a81f10f2904be472827f00e619c433682d705aa10b413285d913b22a2400289e504fe239422782d505ae099405289d9000a4ab4097866d0ce6065c28044938b96124a56ac27f11ca0b5c16a8ad515b709949b14ad599ba09fc47286150cce517c56a8ad787fa54f256acd4717760fcc6824ab7972a01ea13fc61504fe2adc56a8cdd215e354256acbb704fe2adc47286151aa2199c9b58d472bb2483c4394ab784fe0b5c16a826b11ca19b432f82cb0c7e199c49a80330f122edc56a427f8cce095416b82d504d62b5c5de88e50cce2adc9b58b9705aa19b46b9863f126a35dc0f8827e95af16b456b4ab78cce2e5c16b82d504d62394336865f05962ef455b8d1519b218fc0fb89350f12345c5db8b9317662e3c234872b17112ade5cb82d705aa09ac56d81f7176e2ada56dcbbd0cce0b5c16a826b11ca19b432f82cb19d2095c31f89350f1233ac56acbb308d22b5456d872b15b92ef65cb82d705aa09ac2ed865f0ce2167c0f8825517152eee2d68d46976f095412e8d0a97672ecc5db8be70be230b25dbc5c117de17c46214bb397da17c461f4b9fa336343a472c8e5172f0b5c16581fc972b414c7f748e596f207c447242ad854e0ab480048e591ca2de6a028d4a91cb23943254acb85520a9c5cb832f173d287615482a7143a0aa4153832906762e52472c2d705aa09541328b750be22e2a13fc61505ae0b5412a8f7f04ca2dd45c9900f0bea1f8c5c8872704fd1f962cf8b0715962c2c14885c315750a06a4187e505010f6e24a83da8a874d8c12889be88c310e42b0846111ca150a575cae706462baa5b7c79b1f1e155c24094c70bc90e061c080e70fd52da663d873919512d865bf8b790b822e0a5a1c64328362fca59ecde91b3a052c6e14b3b878e)) (q (ReplayFast.packedGroup 6 0x3541b746659e3a42f479f462d8292079c21e80bf1f120a1221ec62d027a0a140a4813b04de3e24796843d170601bc1fa8b8e8c5b2034545813d0c5a20340f381dd1d3618ec1fa843d0cc920d61e895490bc9203631681e7027a3c8ca338ba08f3f1894019462d850a04f40a4813b0c5a1da401e462d8ed218b23b9c4811f1d1da61fa879e8c5b0fd431d862d17560bda316d08b101a4b4474a4285829604f409d80bb00ee164c0f38f3b050a18ec31686371e3e3d147a383b51d6a08fc379876929a10a160a580b9027a376c1428f3503ce3cec1fa91d929b63d0a142c14b03ce04f479d813b00ee02ec2c980b91bb60a141fa8773241a3c7a3b9c3f51a6e00e40c98e9911323d0a142c11b08023cd41428f1f00720ed474c81c1106a06da142c3e72419079e05c813d029602ec03b813b03ce164c6ed811b0806163403681c108e607ac1cd83b50c2a3c7c115828483cf436c09e85870172052405d813b03ce44846ef86fb2a864e6420b848117e6374c373c22b1f1d079e2c381e700b6046c2018f89038211cc1dc864883cf3e4c2c38a39082e426caa1868f0df61b9c6978d2d0236100c243806d08e6002c33a82050bde56fa0efc1f11ad503b62db906f03ce276205cc13d029202ec09d877311ca2edc2c3842901723a544488f2721b6016c87991f71e3102e605c80ed21b63a6a076c5871dfa466407681de92df451408693d883bf2ecc32494f5273103b68cc80910852161c448844f076a274c0de80ed023a06541719145232e34c205cc5870df6550c20b8bf32732120405c8e9304562f0205cc5870df64e64aa1841717e61074214804d00ee3bf444884c9037207040c883b30172077c69891f71a55077e0c89199012225bc01581de976f1dcca32813d029204ec05f8583176e1bec9cc8481177a2e4c5e0c3f9011d2ef62c18bbb8df64e6411f947101aa274a5dbd0db1e7d1be6a3b86f9090e1ba21eec6a70d4a0f725d9c6fb0dea19223b9c14b027a1dcc78f94651e7616345d98f45085622448fb8f349767500478f47738296519409e8f3b00ee02ec5d9864321b61dca5d9c0770176164c09e83b50296519479d813b21b63d14a06823f053a16340e081bd21e64b7a5d5c4390cc91e7ea1286fb085e160c9cc852709021084047879f0c2a49dc21c822b1e412e86a918e92973f160c2b0870b196a32dc39c8c80901b048c827842f0ae213bc4064b99860e0c2426d4b97972e30143908c02972f1cb43938c1e972b308c603873918412e4e1158f1c971f18dc9604b8b8442177a5a4c3eb29652cc637086eb144d27c6409855714391fee34882bc8f971b044f8431996620c645a4479fa74e03be109900c80bb03bc02e418586fa1e7c0c287cb0ff52e161bb92589707046cae3467d89de19f228ac483222e14525bfc4e12aa52dee22789df2332446c5bcc0050512407a0c9c57703252dde12e8221237d2da68a887a296c308b401e4a3d845a07bc51e4b29a2f6062c0a8841721bd1d463a8893486271ae41894127a5c2060427480ab024e1e82583c3e9101640ac94c88330ab63f8a27bc44d09ee109a56ec44b008e16a4aae4adb98624eec6504acb8c462b2a508c25314212b562219394959716b455dc25527092a2e1fa8a8a9513138488686d30abe48bc4354a3d8c3a4822518c6d9295928761128ed88cf7464c409427184323faa075c67b01d609c434d49958e8a26524d7c3050f11265617a89af17e11aee29a86bb132a12721cac395294d201e34283690bee28f42ce449b86ce201a23bc7b3209a126c23b849493e703a40814995907e22822dec68b275511e6096831886171a2c18082be81ef03dc971410181d211e4062849b061604021acc35923e5169684988b30bfd13f60bb930886d7100c08d806d04c639e49b583ff26863f042ca84a11c6e196c2418495186509b61b18700840f168c2fc412f888220b2085c12f02163604a02836b19fa081c120843304da0244338865f05ae0b2c2d182011ea2199c1ec82a10eba1e221b5d21309f9042e27e812f040e02442c693a308e60f9c08589790ce20b5c2dc866d05aa19cc16c8d0719ee43cca068bf31ff233bc2558d030e3a09742d68c39186a14d4624410b840e04bc13680910ce2197c16b82d505960b641539393085a0dac2d1820108e216940858b9900b51696120914c89fb19c432f85a305960b5c136820104da04bc674940519c609b410382cb05ae169466a842b012219c432f93e70b720f643c48995099a131c64c84fd23aa339c66f90e119c9169621580910ce20b5c12093e7229a16e45f9922d099a0f62097c26d012219c432f82d70596176c2de812f085a169410089f327ce16e467083d907d641c44ca84cd101611c440b844f26f633624f9c26d0b7a04bc21683f9079e204c3bf82d705960804338865f0bb6169404882a727ce16e46f786172aca56cc632412f93e6436c32f85db0ce216741368cd5040e024416b82cb0402505c0fa812f16f927ce109826d21b645f466a45f3889220b22ded4dd0b7a02fc103836b0be516f6a6e823704da338c1fc85bc938b08942dec3cf29963ff4409832f26550aae10f951e84db0aac16a82d7040e00e413685cb012219c432f85a30cce50146888cfd04ba087c6208c3f0b7a1f5a155c5cb040e00e495482ab1b02524ca028d1104ba) (q (ReplayFast.packedGroup 6 0x1ab44d9418d81ea163420184730122046c036939d26d647647e393c5060605540e0410380aa046c201806d0cb6040c0c4cfc126d5040e2c680f500aa197498e895d0806046c23985a108da10b41248b2d149612ac0c786490d5a1374248859302f22d3202ac58d080611cc30a811b273a1da431f952700aa1ac43ac8763038204ec081849f03120e0c96d896b03190e0e08d840300da0dae9b58fc10b5e07f20c6c05b00ee046c0e0813b096203d424b84ab0cd6497412592db25ea01fc2de879b0f264a5446687df102e00b41eb8f3729ee3d820c4c4030b1a15143b48055096211cc3ac818d093e040c3b186b12a4e18fc07a811b00da098c9ce8189070610b472a8e2504ae0dac1028e6b07d616b46174383893e163420184730ed218fc07a952700aa1ac425887590ec6040c2a2818d0312016c08d806d04c64e747b182050706091c9b08e6b1caa389412985ad17d90e0e10993611071063621484ec8313046c20191130312009c99080e08313046c2c681c1080611cc048806d086a06340a98fc704962fd49b581890b420e0a21ac58d080611cc30a939d02f24d84911842d042611b421a866523363b6c87a8f348ccb466c3328f9f1d763d742748ff08ccb433c539449f8206046c2c68769080611cc02a876303821ac4a9380f500da4e740aa883b034511ee83a807e87470e8c79b43d7a57a0fac1eb43a39f4a4304781438387d630221bfc11b0b1a070409d817b06fe0d441c183559cf2391c1aa8e368707086c7288e3b06aa38aa1bfc22704323bbc7b78f232ba63d821aac3eb26cd040e08d858d0ed2100c23980550ec607043a7875909621ac4a93863f0e3e024423a8545001601b41ae939d08ae0134296844d271a47645ac818f23ea127c10290850b4223342cd82bf02f219d419086b50d9e0d540818b0f165a0d448d18e2482071a0c567837f0ace215c42a87b50b320e8416182c706f6040c58f437f96422fdc5ff8c0b018a0e8a02ac4030ed2549c2c684730c7e1c7c07a80910a8a046c036911306ba098c4b08457009a137423d931d149611b43328495081a10b425580bb004e2334296818f23ea153402a908513623e143b5816706b2093c5d686b517ea1fd456783a106fe0e0c5f247f5913e22843da885901fa159c590476981ea163420184730122046c03686b309ba11ec98e895d0cca12ac0c986488cf72e5c5ca46659f2642a424a462d8b1a151416d82d505be0b740df8a15071a184c316865d08f6564a316c4ab263a1552309c4d50fea136a2fcc38707224d121aec6a7299d0d460c4811b080601b40f58473273a387c1a886431cd60974159435186a209a4036435180da387c726825303d60acc735842b24be23140d182e103f906262018545023601b4889939d1c3e098c67c8cf70bf2063c0c4818d1cd22a6c726835d1cda0d4409b815702aa094c10a8e67048a184a1a8ce6d1c9a063c734818d025a070418183c306a20d3caa18e6704a60854309c55f17d117e6201854508e6046c0369113273a387c13181bf0372408409c829502aa0e1c72683c30c7e39ac12785a1045a095c5f54545882e4c9a1aec58d080611cc131863f1cd6095c22385a123e243c461b853110ca20a47df41a181720d740d090db26723b820d0c0b90276436c770958503410d761ae89788a1b1634879435d8c860f9c9ef40d5817204ec6e080d51bb24ce46ed814f1baa561405c8dc101aa376499c8ddb1ba614341ae8de10c7e19946ef435d8a1a374c06a8dd90bf2377c215835d290a36ba1aec615027602e46e080d51bb24ce46ed844f06ba143c284851128820f34a1f84690c5a377438584451026202c43d88270a8a05ec0528a2d04a2375c2d6861286bb03546ec844f0e3e04ec05c8dc12672376c0a78dd50b1a11b41f3862d1bba0d742af870b04264d64582462d832e2a7a1aec71f28ba37742af870b266e120408988c901be530c1ae835b184517e605c8dc12672376c113862d1ba514366e980b91b824ce46ed850d1bc217e46ef82270c66555a2fcc50d1bc2374c33d85f90bee07fc31c92ee8bf3374c1158dd303fe18e42fc467b81aa37642868de10172370499c8dd31bb607fc31c81f117ba143c2c68bc48a1b374c09d80b91b8203546ec93391bb6053c6ea85910cf6377c37981ff045607c47c784810a1919ee05c8dc12672376c332c2270c5b18bc85e8f8f0f3614448fc439583b20e522fcc1f11701118633d83d081ab03546ed814f1baa17e42308213047e45dc6e94461827603546ed814f1baa17e423083f5079e205450188130fbe46346e983b506e2118e187821f041d11863798de10ac60a161fa863708c504f60cb81ba81ab02e46e085f9085e044c2c195171cc2123c520891d0de2377426f8de10b4e18dc26b849708c205ec8a540b9817204f40f380d51bb202ec8908285027617e421786fb284a377431683b5047e0dcc97c8a970b4e24dc5cf8de08c5b17e43b48dd88bf3436c6ef443d847226e206ac28503ce04f40a4843d017e18b478e80d51e7e1994119862f0f361e5c2ab902b106903560f3843d027a04ec1428149017e18b437d953f0902160c21785270842105c69a8d330df22e4c4068f33008210049b492b10b5e45642fc864f269603543b5480d87d6023a06aca5909e6509497883b90dea1624925915d0376) (ReplayFast.packedGroup 6 0x11b200dc40d082a1634238861508da0f9c005800d078a006c0198bf303cd006e1e2858d081a105423683e70016006c73691e91b55006e20684150b1a11c4236826f0c920f141e485b107ce006c005800d27264b344ef8fd1012617d403781ff02fe07dc4b6897112ee25fc28585ad1f4506867488ecf242a3a7200dc58d0036002c206800d082a0f140d0803317e611b423883e70c2a079e0f39393259a277c7e88093042601bc0bf902f20ba3ea20f3ce6d232e36aa0d0c00b00360f140d08e6d23ee36aa0d0c26f0016103400683c7082a4e4c95692cd13be3f44049846d08e21254478806f07ce132432c8697173a07fc0bf81f712c625fc197896682ff37446f092151c25024e0b592ac80371204049801f001a535c0bf806f0036002c1e281a10c5a24e403f8e050f2e40ac944401b8276006a0d0c58d001610541e28bf321b63ea470c83f9080d05fe20e83c9078e05bcaa186fb02fe042c86d8d950dd105fe20e816f2a861bec00583c9078e0f140bf86e91af233b46ca83ed193505fe0b7800b274233ac69381e71271024e3b480770902002c20e8015082a007c1e287b702761ee40498fa307da0f344058fdb02fe25f47a38133250205ec8f18ece82ff0f147d1858d022645d4ac88032812704ec1e2814b028a024c79c81a122ea00ca049c481083e10742068015082a007c1e2944b02664a0418b817b01263c1474883ed23c605fc1e64093803e37ec1e28491144e35e46c88d19006210fc54980928f7304ec20f840d082a384c6768ceb029605146e88de109220c5c51347b7890224e43db89528ed31ee43b4806e8f73163403b8481002a105409d87b902f24a04037800b127236fc3fa8e190476471a3fac00b078a381420a8bf3006618b43f5c2571cb51ee609d858d090210540a887b90e0e2fcc316807f0f2e40ac49c87b707991ee6037858d09020f2420a87b9238e18b45f990388f73002c49c8e131bc2138c3db83cd102220548038a030a3201fc36c821312ae38623dbc00b078a55b23dad14700dd1da6456801b8642107420a801f078a05240a1814f00361da43da813302f61edc7d1803708861ee401990db01923eea3dcc22f11c201ea3dbc01f083a05240a1814f0f6a04dca25840d001a550c2c386c30a461a3c51394d71a511ed6006801f1e8e535c771401b829e050c20e840d0036005420a92811a7a3d1c69d954324c6354c86d8f4c8ed31074206801f1d9e3a4474e85871eae220a2acc2210ab11d467208e31028239ba14dc65d05351aee2b990f28d6f063c9364683885618fc2c8959a8d03332c733466597be14d45df462d80de08bc019461384aa4c0a2fcc447221117de2fa87590e0d0e5622090c8860f0c1c1ca42c78a6a166482686b7058e4b5a2d7c0c506d5166e36187048a9b1a1c2ce44fb89f611545ab44eb81ce0de43f544db8cf21cdc34d449f85da030434083470f7112263ae89ae820b03a408244798bee419a23bc51f175911d6096839106b110d62c785a687ff0d9415d43d7804e20c21d1c4ef0a4d0e0e34489ae85931a7c164883f09390e060fb8bfc86ff3b7c05c8e42830b04840c240a789d6029a1b5c2ed05690d8e2888ede86b7031c06188f886a31a741a843558ea219644d7435183aa0e0218cc2fb06b60f0a134c6a503ca0b92131cc79193e0ca4637424f847a4d820aec15d2b51062621487b682070e7410b89fe80bf22bc42a4055a6c607647ac400b80be046c2c6840306ba01b4005902108e60244081862d210a4ad40df8295031201548288b0f1cd606361f594b08313046c201806d0b1a002c8108473037e0a54081862d03fa0b840dc842b12ba18fc92f8613078612ac1af83630cba19bc2d1943080ab046c201806d0b1a002c8108473037e0a541ae8091020618b484292b500a9017e08d858d08060d74036800b204211cc04881030c5a421495a81bf052a176c596805e820716342018473023601b400581bf052a40841b5405f8b1a046c005840308e601b40df8295204202441ae862d210a4ad42ed80558b42541a005c58d080611cc08d806d00aa13545cc84db0c2612043b1863f2a4e070409d800b03fa00fc95a8b2d238e0154005858d07fe466c1a8400b8806046c036858d00aa11cc30983ff040a18fc23a800b00be040c2d0859a80bf046c2c6840300da11cc02a85450312113402f41898b1a100c239811b00da0154309863f07fe136c3b181c1027605ac0b7815502ce0624a9384d5090205ec1bf807f0f2e40ac1e683eb074506261aa8e6a820716342018473023601b402a83ff0c260814a93863f09b61d8c3ac84d50d1220145cc809108ea15141ae8263009a016c08185f90d9e19d424384890b3a0af40c48ae719060c8c1748c7318ea31c459389f307aa03a423b4189831206341948c5c831b31446278c4d18a62c9462b8c5507aa03a435d4189865e0cec6368c6b0c163092081c1c1210a416495a824f08f24bda02ac17b0b1a100c239811b01ea015432e865b263a292c236895d085a06340818249031212ac0c7854d0c921ab426e86970d1e12443b581a707722fd402d859306322d441978b468313046c201806d00aa196c0c4418d8b1a100c2398091023601b40c981890955040e2c6840302360d7403684730122015432e80f5263a257432d826902060634255854d0c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c4ab81d190a226420d7c0c5003626bc3438a5b0e7629d2071c01b00a2038c0d783ad06aa03120d7ca950e7629ba071c26f02160ed41d680c5060a1a84028841d081a00840068015003e079c149828f052a255c49b932101c606bc0d381d112c640540f4813905ca03e425880e10a4205e20e8c99f13a20d1492a41af883a1034006801f0a4e43440d79015133e24ec1a49254835f107400f8137030a0742071c0c503ce0ed41499321126e255c1d681ab035e031420e840d001a007c09981b90a4e410c265818501c6074692a8593124906160c28925066a26120c2c349066624a2062c0c1118e006c471873700a200840068015003e234c00d8737036204ec20e801f035a06d409988b111d622a40c280c51185061607386b9066a061429694c2836304040d988ac820300840068015003e234a062c38d1215014600d8051107101ae20f841d05be0e1c59a40518e12006c0d8806b018a130c0e981d1020227341e284b7099a13445298a2512360bb453d939f0d5e25fc0288a8683a3130c15381d08203006c391806b018a130c0e983c5138e12dc26684d1149a287c48a8a7505da4e7c357897b1502014602883d50201074e51f8723146d031606287230e4a298a062ca910e5e29aa035c1e714f6079c04881b10e12006c3928a5b0986074426881e713821334261800d003e03842618a33121a03141768a1b096e2924035889907aa0fe4080406b801a00541e281eb00d641ca0e8c6a1083e1074006801f09a21a2c51386cf069a06cc06e85bc836303040f389f88183006c06087090e4e23f40f38a7a8183239c00d873f12ce06c4060896703ce13344ae8a7f096e0e5caeb8bd70e361964364852d09a21acc50d894d06f225d4538890d1492277417881d301d20f5415282c88183259c06081d117ae079c53f41d180361cfc0d840c192ce006c39f80c10363079c52d40c192ce0f241e281e7098603042d385b509a228cc4d4894d14e2270448683770d3a075415182e90ff2039c7f240c1836203044b381e70b4e20ec4ba41b192ce006c39e83c9078e1ee44d68951096e0ddc526869f14ea4e7c343897b09a2416c17881d104e624544f082a5065213ac1cf40c18182259c010800d002a007c0d8892511ae17c42a641b192ce133400680150362019c1e288cb0b1a430a082c2f307920f14275835103a2236c2da88b48183030409d800d003e041413c85a7278109e608280bb0682006c39c83c9078e238447e8491098a12b482d8917149e278c17980e901fe1ecc381831311ca2552082c13b001a007c3f840c18276006c39f87390e7a0e6c20e840d078a030408287b711c223f42a582790a5228ec288867f12c63c0441883eb0b5620342348f07086e12149bb427980361ce44708583115e12b44e484c5149e245c074849e820b1fbc06085a7027625e41e28279099a04141f583f907ea38bc6e38df31dfd09e62d3813b12e225e41a0801b0e7e0e6c13c8ef7056a0dba3f7c0c10b4e04ec4b889790682006c39f839b078a25f47808ef706de0fac08284cd056b006c1e483c7123a416c3438a5a820b0d0400d873f142e26d450784d105d20ad425b89010fde284c82f810492fb04ec1e282790a22051452184cd0a96283c1f58eda818303042d38966915f0f1c34b8494818304ec00d873f018225e41ad84d1137a031c51740c18e720e6c47089c90182031c45784c514750d6e1ad89b70182240a4bcc4c30d1125de9e080e292e310742068527098614a22a5c41d003e04dc2a5813291fb23f439c872d15411af635186bd0122289a4b6c941018e25224b5c3c9276d259e00d873911c515361e4854c8d1310743448b3a926f103400680848a97152c49b446f881a1054a7e84cd08dd258e1e483c50b61258637488da92bf164c456462d8fda18b24aec3c9078a3f0a48ec91d15421ccc535491d8e7e1c9c53748e191c22a643a28a6a91fb2a743938a9891cb006c47087390e4e2f5c54e48e18e721cfc53348af922e1ce447f48a1859e409a44cc3c9078a29c42da897491071a8c35e8a26907f2464471483b8386270241cc8e70e42238a374c6e91169079e1e481e6906b134c03247578aee1d5a418c831150d170e4cc89930b86257a418ca830e7227f2406c9ed14421ce451247b78f6e2a4454687391401201620e801f034a56f23fac11301c11ee63dc87310e7a2a823dcca950e4e2a423dbc7b714121cd450247b78e861cf454c47698b6a236a374c5c311c512e620e84150971117647e90b683cf1a1c2d141a1864a0c8c4c1417f8b92238a00dc17f0066006c206800d078a1ba40f3807713be40dc041935b0bf6054c037845d080a013401c87692346068222ec5a11435079e22e86e903ce0f3a22ec6e912f1079e1e28e6d02fe00cc405881703ce389c01c944f1b55079e0f386e9078a39b420e841508ba2c1c73f41e7803605fc01983c51f3a079c01c91a31d91079e00d81e68f6b0fac90a4769881a0f147368e0515f2518c8dc959d1f463ce40b58f05242a01ba374c01b078a55bc006801522710c5e1e2862c82ff006c1e2817f062e18b68619472862f006c20683c5062e39d47ce8af928c646e4ace83eb1f5e3d0409d816b0f6a3c3218bc00d002a1fb40f583f529c1079e1e2956f28e505fe00d83c52222540c7ce401b8036163420684151df6) (ReplayFast.packedGroup 6 0x5fc46f406781fe03f2031c051116a048403388eb11b6018c46f81a30eba03a20d1c05100361ca441f406380a20a543b0806311b10616111803c80c717bc324405180c6003400a87ed00a104b6282882280d316b47ad405180d20f241e288e700a20c5c31f85b111b6018c374854d11b103fe296853501ea2342034c8df01fe01a447140ff80c6172445a40fd8a7222c2034c8e700c6014416f8069062d018e03183c9078a23640f388df11c616ec3b440e98b76238a035c25504ba3a8a033c3c9078a16d2031c8e700a2019c2c5840d00ce105423682ed00d6018c0ff406b85da019c206841508da01ac181841d00a21d540748555025a0ec400a80a108b218fc3b183c9078a16d407e85a1149103f60d1805108ae1c7c07f80fc825b0f1c1e281d481d30bb40358051077204b41468755083e10743678763081a019c20a863f07920f142da8091001a0f1c00f81a70106149c07489db0cea46d44af40e980a20ee40d381a30762115c07a824b030a298445d82f7131203a447940f5878e0f1407a84aa851b107400f8139034e04da096c05100d60ee41d8831b05da019c028806b060604b43aa840d082a11b431f83c9078a0f1c32c859d051a0ae40ea8a488573107420a818f0aa90a36028806b07620ee482141d589560b844a3412d80a2019c31f806b0ec6068c1d882ed14c204b20d1c3c90cee19e42ce8a76825b0144033806b0eaa0f241e285b508ae1d8c09680ff81d2247c29a890881d3068c028871f01fe223442c80e900a21c7c29a85370ad2256c28781a71275068e54e853514cd04b620a8015203e014403587550ec6019c22b871f07920f142da82ed01fb238c07e8911123e0bf448440fd81fa03fe17c869a81fb223442c856701d3297c537860b134901ae028806708ae0f2404882ed078e00540df80fd0ed61a8c1cc806b0a5a4894387818f08b219d433b831f00a21c7c0d180ff11c61a6c44688590ace2352035c2ed00ce115c02880fd0ed606fc03588d10c7e0f248ae924b0cb21ad42ce812d034603fc074867914ed03fe17c82f3140903a60d180510e3e03a434d88e281d303a40df806b00a21c7c176800d078e221c446882b20be216407f80bb09ae125428189df03aa15a436d824b13ea0cfc4c641a391fe245c47d88f506522e12096c1d91d1503f6033805101220bb420f841d07920f1c350874f01fa1b3c4c040fd837e07041c8812d063e0c24206841508da107420184bb0406153c17081a280cf014438f8021001a005400f80fd0e120a34033858f0ed6131c25d88d3119e234429a82b88347005420a90690346076480f42b98a160b1c42a856480cf03f41e483c50b6a0244006801511b6232c18b806705720c64183860b11790c6646d8709078e005420a83c5116212e402e88d107aa14fc1fa8f9885731a841a2428d80a20f241e285b50ec60d3402887650ec60c0c07e83c9078a16d40488021001a005400f84050572013446d88e311a622a417c84db110a22342cc905f036a182c45888bd051a27cc46842fd80a21c7c1e482fd113e222417788f9121a1a542d142fd836a23bc305831911e903f6028833301f90ae61e28063080903f619a88eb00a20f143a78753127a0d3c2028063009a00840068015003e238c46388d3117a22a417a8b8509b60c8419d888d117e417c17e82b9017603f21a7c0510e9e0f241e285b5069b236c46583458b82238a19ac2ed082a005480f81d91d1623aa199c75511d50c660ec95d086270764474826a80d701ac1e383c501ea12ac2ba949e85db0f141e482ed0b6a236c473805105e2237c2dd88e3060b079c46c42f18c82168446c42ed91ce014417688e300d20c5c322846e80d3003400a806885db1aa41e483c50b622582034c83500d1070e0e188bf23fa236216fc58b29f9038e27880e285bb10844d342c9855a4a0a163c725058d015601c8054856b085ca7b42a582de4eba13cc3c709ed09ce11f93a883d315bc33e41d3889e181a08ac0390229073e215900a81bb1cc406e41b58e4a0e120d8c44f250106be214901a83571a142444121871a1d32028c6d100a102f63e880bc8203105cabf40f9843a44ba073c2212259038e33591da80c308d403040dd8c2a334a062c1130981030611492ea80a30144035c0c1118d0146062841d081a01ac26181b30a52038c02880dd0cda1d5a028c05111d503761d583210366007c26181b5083a06b409983050d42005425b80f905ca073c48588c30b4e007c00680dd083a04cc073894111f2249c4db812101860d8a073c2a5003e003406e840d0106107409981ab06b606bc2888903129228ac17680e706d60df408041af86fe048445841ab854a24b449088ed125e0df417680e70b5e040634f8fe481c706cc00f800d036a03742068083083a06b4099855b0b2606c2035c0c500a210741e38415078a038c16e82d5071a0e2c1c3806b075629bc4f4895b0aaa1a2c25589d114ae0cbc80840e381c6031418283c3001a007c0d781d306be0c644bb835f01c6003408093ad01261942080c35f018a1a2400f834f083a04dc0f381d501c6008400680150202235c1098615081a10541e2850f06fe07a4236827301720d6c7378e6703560fa44b6812113a909ce7808e3310b63c1a0f4c3c509a60d6c78091711dd5075620e840d11ed074e06280e3126e)) (q (ReplayFast.packedGroup 6 0x160c4b7434fa54648cc02d428d8b5a0a321a6c1151b650d160869334866b04fc05583110eee1f045364333a47210c4a8b8e6106ca0c96520914b118a4ef218fc15323550c664059166862f13e415c430d8baa0ba2182c4ef08aa0ae217ec72716290be691b852085eb4db484842f18dee4ee2176c00923fd0a8e01b82a2801b00343e541e3801a078a07bc00d01ed0ba6006918285bf00344d142c7801a1b0215cc00d084d008e006802285531f7c7bf42a384ba0e52146c217157509ee10e90e284ef4d4c26c424b89c643fa0f3c7a521b1075618880ab024907464399480838755ac3e641ab8fb23dfa0d1c4e306220686abe812e824f04fc093417f843a553a09cc25503de08543f3410582a24f4207fc25501fb537c84840eba02a1dba074c7270e5a2c5a06cd3d121ce13fc0fc40d39142501a068c00d1e1e4fcc38c4083992a252c2e24063817201fa02ec3fd2621014611b8b6080434c840b3830a803f007c1f483f71c01007e07f8f98803713845a5401587721dc2006c30500a2003434688d8801b06ac0068015003601441e4801f0e5a174453b401f801a02440bf8050801b005400d800d00c6014446388df003e1d0c471868511060b542bb9256803f005400d8063118e237c39888ea802b007c00a800d00a21d7c1f7401f801a01443ad88e2802b258c46d400d80c6231c02e80510042003400a801f11a6034400d86f101050346028828d0e8a03a2041c05d00a2034c28f88cf07920f1c00d86ed0dc6020c45f82e901a20c8c46182a908ea416c33a88b111d61a9c35088d101d6238a068c05100ba1b8c37686f501a1034e02e8051083a103445685230d1e0b1c00d86f50dc61bc404188bf067203460ea805b0122042ca7e88df0c6a02fa041c05100ba1b8c37686f507920f1c153867505a61fec041848f010b1a8428d4083883a1034068842480cf27c48b3405d80a20034206805d010a020c1b48063083a00841e38015082a007c1e288c711a6034c07e85f50bee0b7c471871f0e961a6406c88bf00ce0a8c17786c308ea4f5c44284771162155445e904d119e4f2408288d1115212f442f40d980ba034c07e8051081a0034041808505be1d2c4758063118e0da42fb88e30e3e17d4010801f002a234c34880d101b21c1445488cf0d6a0bb49e340fd8042007c006801511a6018c463840d010a020c02894fd11be1d1c00d953101fa22fc06883ff00ca0c5a07ec063118e0144006840d010a020c1b4813901fa1a140d0413980a20034206808501060da409c8323131d068603188c700a20f241e3810b007a19d419186c31185034e03188c700a20034206805d010a020c1b485fb03424c8434285f7117e166ca7e88df01a6230a02ec06300a20f241e3805d04de231c0d086a10d0a0b1c00d875929fa237c085867516621b9436188c301a64c7c45f41a18042007c006801511a6018c463826f00a2238c3a2801b01fa22fc153869111060bc43b740fd80c6231c47182f50e8a0144177888f0f0e3f141ba88b1118611d445683390749034e19180bf0c36016a02ec063118e0174a7e81a300a2034c1b4898f0346034c07e805106d2230c361847911b104e602888c311be4f5c13b88bc81fb018c0f3801b00ba54c4028832301fa2cc415388be81fb0c8c45f896b11b1034e03181e700360174a98805107920f1c13d810b0dca2cc406986910b36092a07ac3111e39034e02e827b078e018c0f3801b2a6201441e4810b0dca00f459881a101ea1a142a6859b01a6261207ac27b078e018c00d953100a20f2408586e5007a1dbc441868d1322034e19b89c080bb079c00d81a300a20f241e287590e9606ac07a85b501fa018c028841d078e005420a806708ea06fc2aa80d300ba238c47588b1119e04e446840678042003400a801f11a6238c47588c300ce22fc3c282ee81fb01441b382ba81eb0be40f38051034603d41b380510d22006c048905905fa0b4c59881d081eb079c17c801b00a21d6404880fd01ea1a3437581d082730bd407540fd80360f241e386f30dca214435285c281eb068c0f382f901fa070c006801b00a21d2c3ac8015078a05e415c80f50b3618fc31640f5834605e420e801f100a04e407a84d68387003400f87f481fb006c028875900c61a3c07e80d302ce0c340e142fd879217420e1c8b9038622d217cc05103460da44e140d981b203f2176c37b110a166403383a083cf018c17688c703ce2352176c0510d0a0b1a16fc36911e10b1e14688d484f722e413d88de849700f445c83251185068e03181a3038106ae03188c6834706ac028841d0042003400a801f115a234c125828d00361bcc0d180910216512c46f94fd1b0254bc31a8751017234720d1c021003e003400a88d304960a3400d8063118e0c8402883c9078e1b9444186a111d6238c1bd8995119e044c45781a2851b018c46380510e8e1ccc46f86bd11d5092e03188c700a21bbc342801b03cf1d1447141ab80a2107400f889303550756010801f001a00544698051083a0f241e38415110619d447589db00ce0bda0d5c5cd1159068e00683c7003e1c5c24a417f910623aa069c0d30d1e03f207fc3ed1c1103f61e3851f092903a634288e280c7014409080630036014447580fd11be1ca407440fd80a20f2446c868d0ba103a60d588e280c7018c02887610eba) (q (ReplayFast.packedGroup 6 0xf2141d405018e1c2c22282830c4e01ac17ac35f1efd0a661178e1a8507031ca028e4f04ff0aac75142598fd20a0a0fdc25d05ea09ea063c0c7086648cc1e390ed255240dc09d815303f602fc12c8ec51e123cf4704802f01f1096612c827f1c0e0a646e442599d863a2412c8e9684ff1114017827f1dba0874794427f84fe0a66270855f0a2909fe20e8f3a83f7031c12083c707e20bdc312821d1599031e06380dd064a07ec13f80c701ba10bc05f8e31056239c4385871f0532187c65f91ad18d109fe0fd80c7087610bc38f849905320fc431b83f526ca4ba46d38813101640ac3bf8817106609fc22d8e6908022a1465081eb0e56174a192c583064907ee06380dd070602fc11a84b906da3b1425a83cf212e202c0a481431fb63c2479e81fb004e043c05e8f990082427225ac23507ce0fbc54284b51e110db638f80c70706037405f842f05321c2c1b6861f197e50b49cb80611d2e3a240ab84f51f063d5c18d44b9870612e42768e0889730e0c1b692131b6d0db6222870b06d912d60f5849185624b747e681c68707031c06e83f105ee18dc11a83f5212e54b40a493391d190a66849871511661ffa06ec42f0df605bc11f946f114d031e06394051ce21c2c30f8298818f50141c18fab01ba031c05f814f046a425ca4d83eb1e1242a47cc4383a80a1c2c22280c7017e15a4761836d8c3e09748d0835fa6da184214cc29916290bf631293cc85331c7ca61871511664eec32c84d90d660a7a063c71f018d0a16224825d043a43fa06ec71f018e037405f82fd1c0e38248708da281bb1c7c06e8284818f031c45983b50532147a17ec3f903ea46048f6821f1c410a661da823f0532031a06ed4210ac2158c8c08eca818f031c26c94c30c3e152a063c0dd0b36169c1b6861f05fa2c4c572838306be046c06f8afd155a14440638411a80a3c1a1b6c5a7082250b43438789135e0b341b6942f06e5037606e81ff0aaa1364a6184b9096a15341c88f6b09222c4c261851115f915560ff859b0aaa187c17e8b1309862af457e835f1ed61444556455588221a1c4d7861f05f9037611f83b5082250b438a80dd0d0e1552196cc7f065a16d43a28733199d16d61968c7f19121cac64245af9cea16aea428ec8826b055409a429992320a644b244c396262c5439087251622130c57f45a389b6410c03a82b88b371c6c38a82cd0cb21e222ccc40b154512e60d984b88acb15947cb855f1f310e361c69256869708c41a5448987ea122206cc15101b1164e10a8aca8abb11542ae40f7801203da254c45109510dfe279837e85c30b5c17042f1885e0bc20e7c58b039d05d624781748aeb02446a942e384423bc2081c62702050b8617082e28adf11248e24569844601f22b2c5630ac23e7a2aec19721c911f66088bff0e4e303a07bc47d01ed15564d7939f054103de07b84aa89b313642aa873d0e862c5a2aacaf10e6a2bca29fc53f0abe158c7b3454d95622abc39a8aac8a7f3db42b08f64897314fc25c454b96222c543908b128a7f14fc58a8725162514fe3a0872f163112e625c8b0285fb2bbc17e8b128a3f147c29f87430e622c62287c50f017d14fe588872d162913665898b110e722bba195c32b09b103ce07980228a730fd4aa840e9963603a4ae08af08a6f06e43ba81c0896b2b045618abe87c30f9425a83e08a53222c2ae8bc6866f2ac444d8aaa86570cdc19592fe866f2b7c19b8ae88a3f2bbc578872915e9146e58485c916150cee5708aeb06520cec56f4415882a02fa287c50f1cde0534718450f829e05247834415aace1054737432d98fe4104657872d18f90376645832d207a037439a8c8c89ff41f473d44f787f2459a278c3f9296113b68c08ec489d70f8425783e489b71b3418d404f8fa61eb402744d389a62e9a26ccac5158e0c8c56444d397921c9c5e544d1808e45fa262c615137d130610e917c8393072418881c289732bfc39a8b00856f059c15b44b7829a563a060c0c121a912c62af84e1200512b6761949b1d11127e24191188933388c71383f187ea0fc2248c63b0f3d122631d8862890b091420844798abe1384943447782364a3a23ace4f0ca63c72237c657093107ee087802702a2562405e82fb03f606dcaa3829e884f055c21344599dd203e478e4457a42a00f221bd5051e0d109e27a9122884b120c744441f89d20fa220ec4e9066910560a38e40858310bc16086970dee14a2060cffb0181103605c81431db90fde109822f07ed0ffe21787730a410fde9d380be87df160c73095170226123c3788d5487d30c445fd4105831604121e4d3f51e3902f6058815121a1014e0f78ff722061e8c05e805283cf06040f343c782d643b21e2d59f212d0f0e77483a587d644921adc35b1fed0e560f8803708863fdc1ca87a0821304242e485be874307c401e439fa8fa52c21cac7cf03910e460fa81f11bcd0e2e24183eb2522459a1c3c14501a90e1610c8dec860f06f418381c083a3463c0e8434b8daa0d2a1bfc6e309d90df69598818862f175c18b4325885e123ca72832486f7163c90f43798b1e421a08bc1170772059c46e4185843206121bbc48f1ee90336055813f01990dd627982b886d709bc085924086d302a494d4367a4f642121b2c23f25390d8e0b084f5086246dc29385ed12e6224a1add30f0f4d0d5610e81c486a3) (ReplayFast.packedGroup 6 0x438478441fd8042163c08d81fd0772055437982f90eda1ab4358915d055b0afc1b741fd804202fc0fe8f671ce23e647d58f09045e57520fec0210a1e163c08d8085031600ec4f381bf013e0efc0fe82ad1c9e3d6c7b28ee909c20e2c01a86d10426506a156c50f017e294415682df9cca0a36311828c855b08bc84b41fda4de3aca042c50f010a02fa0d3c3eb23a10216042947d1c9e39948e98e20810b0214059cf5b07863d92042c22f010a3e5c6ae8efe810b01e43c98fdb07d624ac44a84251d8500862c7811b07aa02140108f671ce23e647d58f3d028a0fac1159096810b340469a8d7b1a9a171c042835d028a1bcc24083e7017e08bc4954021822e0f54013858f023602fc20a82ad087247bc4b4803b040a069c0df819522c2008426380b3285a492c18e876d100e0caa0d3c3b1034e298404f40b3804e01cc01d82df23de163c08d81bf032a458401086ad0d6207f4070931303b202ccadf901f0cea1b842cc43c58f524b4a156c58f02360ab40e08f850762421446683e7078a393c732862303bd10e620a80bf087238849cb8e9688731074a3e8e4f23a6399220ec0790f263f6c7e98f1d112a3cca1eac0b102a2009c08d928f1f0a43420d6c0eb035a0e0ea028f68835b06b40758383297a0f521ebc165021e0f5a1eac3d51bce07748c08ea287ab07741ea43f182d611da1eac6211eb60fac7518af91eca138401b919e802b4bc41ea8014870706b4a5e838287c7044c0b381c087ab4ac4205841705490e5635283e2870703ac86d8e4e87032dbc03d435fa812224c00489de838f071c2f242fd82ae13d40c589e728d2241420591792811098e274818104c503ae075835f03590bb60ab929b03761e0417640f796ce2d8c29a8b6c81d706b40ee82fd1d8e111c07b838315f2382c0758f3f03020e02075c1dd05fa03dc0d68fb507062be4705816d08621624763844709ea35a4a0482a501d605ec1c0c3f9070103ae3718589290e03aca8984cb03750e0e8d28e7283f352641e840eb83f203aa1b4d5031d7103de17e80f706cb50147d643018c760c021afc439156903de0d692c305fa03dc0ee8ec706be4604705435f83ba3b1c5958621072a3e6a07bc2fd1ce60774763918d0f2e40ac7e58e0b23223e6c020822b23620f9ca4d80f6867b1c1c58941e583ca43ba19ac14d093d0c9e27091e686030fd457d42fd8c5e538a17ac2f50ef50be63b79161073206ea17acfbf0a7a40ca07bc8cd1e1500562c486f50029007600e80f6835b50140d641c78faa071a131d03303cb1ea42f941ad9f623d9c0ee8a111d8904d612a82191c3503761118e3481a710bc37d823f28b651bc17c40c7a1261c5436382b880d3031c03480d3280a03747b38627026a39c457c835e829f08bc30941359ece4624704828314a2164c7cc40dd80d25014069842f018e0374919904505ee39c49cb8f3c81ff088ca0940d380d2031c07f8343280a3eac738813505ee053c0698f67073a08bc313807f04b21e6a069c2f7068639c40c58039265a007c11180351e12044c0694135868639c47d58d7f1afa062c0d68f670432462470489e7082e45ec09a8f09061e435c7f09268835b062c1da8365023e4dd4ab440ff80d250147d58f3d289a03fc17b86d7028e06b473894e71e12120c87b8d5f0a3106b607f939705ed03fe7d594a91ce2051407f91691ecd03fea548e7106ca09445fc406980d203f631384450e16095417a40d989c2189c22280fe80d3036406380fd035a01a472794a90686539c57c8335017d01a60d680d90e3e031c385861f01fa0794034833d017d01a621786fb02de01a426f88a680d33d6c8f5887300d20cc20f2c32708a6011c21786fb02de098c78e84f52a1a45fca50935f03ca0f92131c44509d20bf20d6c0fd085e187c08580d90e16031c38f803901ba411405f82630e3e011c853926128c20eec9dd81ac81fb036418080fd1eca14fc30f84e11eb61114385910123d6202c42688730a820cc41ea83ce81fb0c0430f80d90e16031c38f803906d203f413180be86db51342748f3a84c710148618ca122ba530c459826281fb1114a5483651cde094427080fc86d3031c06c830106d202fc01c90e11c0e44d47cb4369818e0c0401c861f0e161c7c1b293bb080a430c65043018c3e036438580c7008e114c180853f06d23d92180c0470e161c7ca30871b162906b664480bf208606b463b832d06460c04634436989c237e219ecf5b088a01cc11181a102ae534c0c5884b2a1a007407b8ee90726052403f8b65166e14ec3c941a184463c7407a84e903410cd678e8ee9009e379a193c453017e10bc2228073044601ec3c9877b28a2137c78e82b92a1a175c18d838f09a10bf610f918a835b4d449308a2d16da06b4644833d06820c9c60e8cd127ae31da141c401255d0366063871f05fa1c54a16871b11664eec0ca85990149013e158821d09d20cd4188813f14da1f1402787c081a7054406c81b6818f031ca0280d305063d9c08182f6850750140698283295239c21afc1391c110a0ea0280d3018e3d9ca428ec481a75014063828306be189c385806b0e3e52a405f839d06d24eec0698c8886d3312ca618c2a86bf0a0ca0280c71d460d7c57c94a91bce00f40178ea3088a01ac10e827b223e1f6c0bd81810eee0da478e435f9d463d9427094a9050a)))) (q (q (ReplayFast.packedGroup 6 0x5401f81dd1d8d00fe00a8085002618cc119803f015e26e4368953f0233120437340f782de160c1c040af802a021411980af03ba12b2057c233002618cc05781dd1d863a5c3698145134102be9fa8183252a3b0c7628481151102160ee8e20807f004c05f86d5046218cc00a803f010a02bc0ee86d51d12266ca9a40af9d5e398415d9516810b004c38f8c1a807f004c05f86d504620e7431980150e3e00fc04280af081a2682057c583023613d40ab9355245202bc05f8ec51d1205245b58b5d05360e3425580f6810b02fc009871f010a05a4534908b1d2e050c51a403f802602fc38f87070232143c01f841482331b546438b6b036632c408c908b08f63ae208cc47b0ac900fe9fa81831d8a01f47614015802600fc8ec81191ce63ec485480151e163eb431c82051e7e02e43cc91a8840b08ac2c191d91f62111c200811b00f61e6c3c987e91fb642c41764119802618cca2b40af8aee046c0c78157037100fe01f914905190216013811b015d00fe73991911f3500567398fb109623c2a009d405002a02140128af9007e00cc7b280130866572452a959d1e3a1e2c05f80f521ee3ba405590570231004e2be8af91eca0814774828702d60ee416f81bd00263c72143c205017e3da457c8f650db23ba41438f1d09c60cd2143c57d02364472102c57d021e05940e083b9049500fe0428015050e10cc0128a552b3a00fc05f40f387be4dc4079403fa116099c57c80250c4200842d6862300d631142db8205007e1fb2143c085002a0a1c57c8faf1f6a0acc78682f3890607e2159d08b1d923ed40878253056647340f591e0850f02141f8808515f20054845824b050e3eb45088ec2850f188405f82871f363bfc31789f121a90a1e2be811b223a02fc14383eb242a3cfc3178066850f3c2c11886d90c5e0faca56424b804a05948944085802a422c1258287006615f40429425085e1bc4a0480bf00d611d2042ce4f1eca0cac2be908b1d4647647ad808507720c740d38ee8810b4764727908b017e02149fa93971e390a1e00a828721164764152ce21051b3994a3e91d2850f092c00a828702760a34a1284ef017e2964179428d850e005484585ab05f247642be83b90276422c146818f12850a36115828d028a0db2143c24b002a422c14385af284a15c405f84ef0de208bc1ff4287802a422c2d58287002a0d742be83b9211614b408d91d9054a41dc7cb42a5854a3ae41d28e88854b0c8402682570c46099c152428784320a1a1aec01506ba4764845808486bb02fc1178287802a476405d908b050e4764845835d06db3e5c3f58ec286bb422c8ec834100fe433c3c943418892110475c432b829605141e48ee8863b422c7518443006e043c0b381bb02f62562180c3410bc10be620a93f50a1d0bce0a181491e824fd478642df831e0ab60aa81bc850f0a349fa8286849700548ec824b1ed2393c68f8f5a849700542bb91d90236422c296804d05be0ab4190826704960ee4035862305490b7e7398e211cca095ca3e90c6855b02fc117801523b2422ca628ec70fd63e6a152cc3b18562c8c2b382f310ba1eec3c38fc8851b3ccc3f58e96850f3bfc3f58e88849700cc7da8e7522923b220fec4e1050905e612a824a802b50140d68015086646e40b5813b15f25674ae480bf01e218840bc40f19ece3c7477480f506da03c20bcc1ad002a02ce21991b902d6567452880bf15f20a34010ceff01823e5a00ac01500660084200811b016605e473a81fd2a7a01b42d481eb091107f673a8e5f1c4d05e620081ad07de00cca028fb31e1a16ac9308a2d2a7a062c9df817b1e820fdc86040b3802a00cc0598e7f1cea39ec31d83f529d502ce00a80330042100405983011f5e3c342d58a2d031605ec7c38f40816742a40104015835a0084a02858f080200547278f6701660ee437987710eda1ab4358915d21520ab477492af02aa3a8c5528f1c81673d9c2228e4f0b1e100405f80b3085e1bc41f794091dd21034a558f1c816702fc72790e11ec900562c78041016639c4222862302f20ee437980150eda39bc38484e129be52420bcc58f080202fc0bc842f0de20fbca0482871c62390471080ab027e46ca0bcce6f017e42a40608e308167163c200811b016610bc378817907de502405f81fd050f1004930953d203a12120fec40d045e01fc3cd87df28860ad474b40b38b1e100402080b307721bcc3b8876d0d5a1ac4384915d21520ab409d92af00f21e6c43d88710c465242059c0bf050608bc059951f1d8502ce117951f21c23b12010d405035a0084019818d1f39008608d8021016605e6217858f054a0ee40b784f32a3a5632059c021017e163c21786f1281202cc7278f6703423d6a059c0bf14a20b7c2c7842f0de25024730811b081a08bc84b83e7016600ec8e38eb30902148426e841728de0a1c80f40b387d60be2010c58f023600840fe817907721bcc3b8876d0d5a1ac4195831d01650caea3e8e6f1c823ddc718431d823605e48ae82ad02760c7408d81bf02f60644925866b0cd212ac24a85b109aa0f9c1ae832b1dfe2994799435d843210da195c6230b5a3294656850b19910c7683b82f99d7210747cc417982f202fc0dc817b063a0be47ad8f651e3a1ed4774431da8fa39bc72092151c610be605f822f086e0be47cc86291dfd0be605f83eb006a) (ReplayFast.packedGroup 6 0x12c6a028e96895b501479f44a7a80a3cf2250d4051e75127ea028dd8893350147994495a80a3c72244d4051f311216a028efe88f750146fe4477a80a399223ad4051f2d1186a028f5a88bf50146b7445ba80a3e7222cd4051c0d10f6a028e0c887750146f34439a80a393a21bd4051a011096a028e88883b5014762440da80a3b0a1ffd4051a210feea028eb887ef50146db43f5a80a38821f8d4051d8d0f7ea028ec887b7501475143d58892097411283112b0202521e4c2372a6d0e7612e839c87873f2c409880b0aae1decaa084df2a890efe22884ef05710ec60f88460874b19145064291885a00949b0940b05224df21cfc07509ea15d4a04439d88921e8443980990c2205ec38483fa872b275c2a7438d8c7e296420b9262859305a4164438ba8d633e2164c2c920910e06320921c86e340542de833a86df568c13d436d8aee4a321b4c02526b5058621884f502c1039e27480e680cf08dc2418066810308dc0404367872e1d9a0b0c1610a4d0d7e24694ba86bb0ed4aee8167021e06648b6801106cd0d463ea8b8a868f023413d43418072004a19ec25d0c2103ce0f880f2866b1c2c195c64b03590bd67ed82f481e708546fb402b805603ca10bc1571c7d076610b82a4815f0e7405740a783b2029a18ed3a507a103de0b78bba818b429c1da83e3018a2b4c07b408d811a05fa18dc25d1ab503560a180d485fb09743eb42f9a242366c09f8d9885db138411b86d90ef64fea073c18101cd0b7e0b4811303050aee2c18524854713bc217824b2142484424782a2856f10c427a816106bd0ace130926a841f0c44112820e854b13a494542a393ae3ada0e4c1f5043a072214dc15324410a662708d2283970d1c0e5428d82de41b2143c22121fa438a11dc23b2a690a0e3d890f684ff19042c080d284b305bc1a8424b8ad64c62118c4e91a4507360c79486838f1a9c1ca41a1a2ba4d643798370826b1bcc09a4179871e03c209ac6411df1027e3cd87df013d046e12e822121fd045e0168ef481ef429c08e82b681e30c6c36585a2817f40fc49840b3876a062cab4811f021a51840088314813f082c1078251061e027c05280111619020615881c680cf1b6401fd4c907a100d611782311ce500863bd87931395004e09a8067211600840098af908665724a5494e7237200f409d940501e1004ea0280670042393c01f801308a628b404089e702f63d9478e8f87006a3ba2009c03f00423d6c009864f269611dc08b83eb0102055477480f71ec900fe010803d00ce422c7b3803f08a628b485489e702f63ba411a9518807f00847ad803d00ce422c7b380130c9e163c01f8f6505fa068201fc021007d0216a9083d080cf501405980211c9e009457c80bf023600f403395c90109019e01080b31c9e009405f811b007a2be47b280130c2a3da403381791dd1046e01280210026185452a900915523da207bcf771e3902fe1f5845f1eb502cea02802104fd00fe10f949b1fae3ba41f590a91eb5008601f802115f20a0c8d294b51c4201b610a920321c500fe010808100422be41cf80210026193c2c48615007e422c0ee86f114a2211c10c80bf085e502499c806d081a0f9c84b403fa80a00fa036ce61023601b40f59409081a01fc3cd87d3212e0734a844081802605bc23b864e806b00ec22995b724c229848f74021a80a00d4010908b03ba188405940218026020430a80352b920094219959d14aa02fc310821701ee00840efc5ad07d60a8a0c1c75f271505e6009864f07e2092a040c0130c9e00d401286150c420fc405f8247042e02040b281791f5a515c761417981823c2ca848a30806b004c30a81df030600d40bc8e648307422c08d801308024984988953d215201b4ae592710942129c32786b10cb6163c1ed403583be004c10c8615050e060c01a8d5d2a1100d6143803502f23bfa0c1c07b0f26422c528818304b10a1e0bc8f9684b351343bd41df83be0a9473791d91ce21384710825588922d2a0efc1df23b2100402082551d863b14438801a84ab004c30a93e283bf004c30a803e82f30fac0ef41358c96004a042cea31eca3c7400ac4e30509004e0428015002647640344085a80a00540098069211602147ad8ea3006e04d4727908b04fd04d600a80250866572452a959d08b200f2057c22f0292405a042d405002600540348085284a02fc1ce8af9211602bc7108627026902be009801500d20214a1280bf073a2be43138257015e225412c87a6815f0a647324085802a004c034908b010a18f4133825515b102160428015002601a484580252b92295405f821704ce02bc07bcec31d2e0d040bc40af84ae189c56c4085802a004c034908b0c3e0a9401fd3e306d10056a028013002a3da401f8af91eca1b4c042900904261564a6585e303d60f9c434806d2056043c86a8ee8810b00547b480130c5600fc00a8f6900262be47b286d3010900fe00a8f69002618ac00a8f691c9e089c00a8f69015e00fc0098e4f1dd20a1c07b8f64850f18ac113950a83674cc486a40af802a004c7278f69044e18acaab8f652aaa398201fc01500263da43158013002a3da405f86d5087a393a00ac015007e06cc0579008840b156c0bd88248367005457c803f1f5a004c38f80bf0dae18e457c833c815f084c31091711f35021638f833c807f004c31994e2802b)) (q (ReplayFast.packedGroup 6 0x14e22482430dd209542708639005e014a1d6ca11065d0dfe51e8449002a18e427091f0865f460431d431f80ce263a0bec25d237a473a0acc2ab087243bc44a80b58b5e476423b40a9802a02d415580a90b564fd4268852f034e11da054c2ab016a00540ac85af23b211dc01b80a882b300bc054c44904ba482c8834015816a056422480150d3610ec017817d29ce130c24180a9242e1252054c69b087614bc18f8461015245020bec159016a00541c1869b087600bc224817d06fe12520bec31f01520a1a00ac0b50aee082c00a817d02260594a7381ed06f612b4af0842282fb00542bb820b016a12d424186c70aee082c1e3903b0959005605a84e302fa00544c783c703da046c2a64329846e178a0bec159021602d42bb84830536263c90a83e7032605f41dd83ad218611441ee952882fb056408580b50aee120c14d898f242a0f9c0c98141015602ec271852d0d6e06fc07d80cb0f561eb47ec8845219a44c4a76851902fa0ca419786d70ace215c41e90c30a5a0f4c251849d270e316a35bc4e302f644c43e385f285370504055816b076a06f40e0817b01f61ef2105c18f02a60a6c35b839907261d9a0acd18102b214bc05a852d0dc6112490582570892056425184510aee1e84439862323ae40cc016817b07ca4d3c2a9415984de1a6c05a918108f600dc0ac82570fb21bdc24f81530d6e0c3c10590310ac9082e374821304151bde27191ea816b002c05a938d0cf210b41f3839923021bdc8b3880b102e11248568b331bad1bde9c985f7232a371a377d05d1e050dfe2718686816b460405a41998f2a391a05ac00b05561124377940d1b5206646d083eb166602d440c4199889a15dc1fe84a32746151484f854f03320dfa377c00b0556367431186f70a5e493c37746f78556367431186f583be3682377c2ab1b3a095c22483fd270216a48fd43138556022c21c825703de2ae41898ad08ddb0974224937301311bae017825726fd0a6e1e0829a8dd3054c4b9831e8733054c950831e820f0ff49c0404b87fa1aac025844d07ba128c2b9894f0a9e0e6449a9529020e26ea35cc6b916a90f168f59246825f09741e2812e8db746ecaac41758afe05d2084c10923810d4e0ab84f51f06545c7308f5706a62022367c4e127d919d61fe86c882eb1bec0ba400f8d56003c36d437f87fa4e0422583dd0122191436742e186fe0b8433a46e78806549a372c61921211b8e24f91d9094d1b8696e898e8db74e04355924d077d1b3e38695288a37185c40f41098a364cec08446cd8c3e552a365c4e309c2127c29784dc8d93190c9ef46c7868e263a200c63b08561634448837d87d637920e3d41507d60df2020c26f021610040208a85038e4292361c577169d1b060f58491846a124235ec0b90d73120493946b591425332357d10f131d1ab611c936e8347068c24246a9940604ba353c14b028a12d2352c4451695079e223814703cd1a8e73b8d591ca11a7e1bc801281bb1e6c3ef80dc8d3b1ea486e469b8016004a34cc3f91bfd017e02f8566835f05a424781ae8d131a24345469783e227ba2fccda70bf23672129c4dd0876111c1294695a7f214ea171c6d906220b8a129c21b04a643fa33ecb7f0cf91a4621693c28d1f12049f4468b8f3a394a344c4e1088e1a1e9d28fca81cf111c07384a08cff50d4717467d90ca17721d3cf95074e127a33cc42d24cd19de111892a8ca71de47284161885a054c04392cd0012161c0b046518c2a18cc0d6464b8db20e7a31ec6d50db2147a1d3c43115f24a8c81b898f074e135231dc013087518e600984dc874f0c4411280ab027e4d741d346378db2178a31ac07509ea0ae2316c24128390cee19d898e89b73c0431781f704362b521adc21b06b50bd60fa8dea82b31e848eb413390520bd2058c159016204cc26d90608c53513c7d046258f52025a310c80b079914de46285368c3705ac11e941c8c270f4411b94c881d7185431380ea8c0f174c2d745599b9e48546ef439f83ea1562006c44d00190bd622482f486bf10bc1cf411b8892046a059d459016502761f5809c85c316041af40eb84de03aa167c52d00d105ce0448172803b0b3c1704017802e00722f2c42b0bc917de01b802f1b8d17b60638cca863b112418e45cd88921732042c2390109179631f852a8bc311248f843a98ede0ea43b845d3a1b615922e8c23721c61f6c3e89005068e13522e6c25d1fea336a1e5c63f10fd048e4338123079655022e4c257112a46ecaec43cb87961b44abc456d8c2e36a2140c2570c4608b414043a38ada0e8a2e2c21d0add170e11b902e8aa308742a845c183561e82006c56d035e00341d143579fea09ea0b0d23106ae05822a8c1810add040e081843c872b0e542a84035a80a00d220ad405082903d6a0280f48a1f50142874391a80a0e422dfd405289901aea02806a8b7b50143a845bba80a338a2dad4051b0516c6a028e728b5f50146d145aba80a39022d1d4051ce91666a028d868b2750146bf4575a80a344a2b3d4050acd1596a028e0a8ac750147cd4561a80a3ec22aad4051f691536a028f0a8a7f50147b2453da80a353229dd4051cdd147ea028fae8a2350147d5450ba80a39c2276d4051f651376a028e0889b3501478444d5a80a3722268d4051c61132ea028f0c8987501477444b9a80a3d9a25ad4051db9) (q (ReplayFast.packedGroup 6 0x55c8db85af09a20b0409b898e82070004155853b085e160c0ad85a3020605ec8a584d102fa142c0c0870b059e16ac27a8157281246dc16088b30bde319c4c7417d820605ec0ad8001055614ec2c1842f02fa055ca04923d039a0e4ca89855309664ec20bec2ab020605ec000853b22961344a12898f016a03e42d541038556056c000853b020650944c785c5016b0aac01780370169056e15584370fca000429d86f104fe39844c7834709a1040e155850b0b460004155853b059e185422481fb2ab2263c43e8f890f5242fc2d7408982b60004081817d0a7e1a6c7bf808908b105f6000810325520f1ca7390ed08b2263c2088153005e03e42504103820605cea54898e820748cc045844900d6040c31d802f06ad040e57c816d246610cc0b9879d020505ce2c186f1240e50240d587a121de051c26e415b80020d940ad87a10fb23dfc13d834f0705056e0ad914f0ac9056e0008af906c904e634d85ae81c7038c13c40e580020aac09c8e7b039e0394733413987f2000415584490856187c09c83fd1cce1174a2741398e3e0004155859f15b61c2c73b40b184ba00bc1558e5301621b340be412f87fa003a08bc4ef0ae610b4226925f1f2205b47c683a3095e13240c18394817f05cc19940a984ba0a9204bc2dd002a153a024c2151689005627c86c50571000609791810092000433c85030116005422384e1012e02545a583c51bc9025e00a84e10092000433c809703fa01240008e031be2186c2f08de4812f00542238049000219e49c981fd1c06025c6e340158092000433c9393002a38040d38dcc812b52a42c682410c862fcc8a68b430d1a50b43808381017e5582025c62702710126000800b23020aac66b80a904de042c0f38001061e11342b9811709be138c6cd804b050a219440b8b331b420ff4251938126160122025c11709be0004155830f0ae6079c04a856d015209bc085864502b655040d988651b32205c5998da109521c3c025415b89c6366c28186d90a0e14242828d9f19462d9c653815b0d25045e00082ab061e15cc04a856d08920f144118da10f4221cc1fe86ab022e4312187c1e7055602a40008da709c219f41e28dab1b42162c32293a28153079c04a82ab01520c3c6ce856d1b4e1124193430f805e02a40f382ab0d1217e2142c5dd1b55079e04a82ab1b52079c3ce8e5483cf00041558095016239ac1fe83f9012a000415580a90b1a549c73e8af70abe3a02058c3ed244d025604a82ab016202a434d8da7012a0aac05880a90d1504b638586ea816303cc000858d012a1a6c29682ab016200cc385855f03fe1a5c5e5859b1166530c5e38bc90e722e9a058c0950d360aac6ce80010b1a02c4224808b0e3e1bcc0be81ff0d2e099c12e944f17122e4409688188163079c04a82ab000202c40be81fd89c20f120f3c0b109c20254000869b03fa079a12ac18d1b4107f6155869b039e4b94224889d23ad079e155879d1b5502c605886270e16025434d81e705561bac6cf41e780021634313855f0e16138422482ab0dae1d2445288a310863f6c4138517096e144c877854102763664240849702264c8c26b40b18abe1c2c38f84e10a5a025400085030556002c01e858d0dae02c428b84b70ca638ac08993db0e3607fc34b8bca82fb00cc0e78e4c825f002c000409584ba1124000864308560aac09785732af6167c23592e507ce56ec04a412f825e09742248001055607f473481e70b5a1b9c73f861f02f907f6155812f04ba00049fb8da7005e11245b48094825f04bc017825d089207f434e809883fb07f40008643055605ec0c082991c7e1b2408090e707ce38bc108d101063104be0fe80010c8604bc0bd81810016000415592e51b42366c08090e7038e3662097c1fd09c2000415582110dce04bc6d0421184ba07f410884e1055604bc736421188921b3c312885283fb19d400041e785564b942248da71cd22084a2740e581ca513a05ec2ab028e10e2000c2ab000202a428580bd089209741d640bd80020aac05e85aa826f0ac418940bd85560004054850b09c2112405e898f02aa046c1098215044210e42d883b5034204d42d1861f29be556208dc25d089243fa05ec001055602a40fe850a8003000408d94a921da263c0a980bc8237095408d80010a9a02a4241856103ce04dc256829b0ab62b8a09bc00103ce08f40b58087081e4d6c004811b015215842248137061e09741ee821083cf046c0f3425582360004a7381ed03cf02a44c781fd0ac1046e00a800103ce263c0f6811b09c21364241903a83cf1b6421140bd802a16fc14240b1a202210204bc4e1065d014e04e95d88003014c1bf800081131f7c3d390ee80a709540298001002602a40f3849d0112095c0148449022602f416680b102f6170404b449d8892159434e90ee83cf1e7431c414784ae43bc6ad8013093d0006029808b00d612741c180a9011212e44c78519092a03d40a381e700024b1228cc08b00d6014c22493f50c7612e4017869d0129127631d83d3805e1732029c01300a6263c1e9802f006e11ec365828487a70f4c8eb87a100a6263c3ec827a87a7014c4c78449011618ec017806b06ad0cbe8e1929280a7014c12ac32f002a16fc12a43ad8d3a356a029c3ad065e112400983d304861ba4029801b09b10f763f090dc87a7159400a80eb0271) (ReplayFast.packedGroup 6 0x49e29680350e3e00dc2ed832b0083054c34f8041006e00047ca84590153088485740418c2e00da01ac0370c2e02a400082ab0a76022c093815702b2263c01a8447026616bc8e583790082168c23b870b013904ce0548001055614ec045812702ae05644c78447026605840ad87f710f60cf20b0c0a900020aac29d808b024e055c01b8159131e04cc01a852d02c205f6368839e82c300dc00082ab0a76055c2c18161078242bc1cf8349067e2d6a0b0c001055614ec2c180370b461b5465b915d0c62521a0adc001055614ec093815702b2263c099802f0a661bb2099c03500020aac29d8583006e1c2c2d183c11f9642bc1cf880b06920cfcaa9853116b500d600082ab0a76160c01b85db08721a6c30e80350b5e04cc0f290ef0dd61e84298886706022aaa0acc2ab000214ec0ac91810b5d05667c4869a826f48f4a0484810da20f448169540824f0aac2d581270b5e00bc929412783020aac000853b088e1a6c7c4898f027e44ea08dc3f3218d02a6054806d0d360aac6ce802f006e02f422383c324a6055c71d40bd8a5a00dc00082ab0d361a8c6d240a980020aac054800b1b4a02f4081d1971ccd02f600580370152185c00082ab1b4a02f4223833d07fa0004155870b2a4e39ea05ed33310e502c643c8546815300dc2ed82ab01521b9c3229435016215b437a40b1a8aa111c01b82ab0786465c10b40a9801602a438580370c32111c15580b1014602746d040b18152028c22380370556146c1cf83c30daa05bc72c40a9814602a204ec5ad013a1832054c2ab234639b2045c0bd0152046c0588159015202c4045839b00164a8c08191811b8902a608d80b10152130a08dc52d006e176c1378127023603ac19a86ea824f09bc08d869b09a9046e058911b042604da058c03700020aac719841101623bac08d8dcb24461724780411b800200dc0588eeb08220aac719802f0cf2136a058c001016200da045c0370002022c08d8eeb016302c41e98dca816300041558e33082202c401b411b8002022c20884470236002c6e5408b817a022c223852d006e176c05481a7098502a622392a322363e544c78213015212d2045c0370116049c051815b0bee17320add36105265662093c12702b3028c8d18ee6824f06ac01b408b817a00040ad81610116372c00080370cf20562045c08b017a049c95191ad15d905860ad803707a61352093c037017a111c29685db0002049c26184110ca2060a093c17d02c206cc093803c82c302f4216817d01160a9c2238177061606cc68d857f0df2196c15f82ff02c21dec18e880b090240620b0c4e902c23b5a0bec15b006e00047758a3d1b95056e005808b017a004c000815b15f210420adc24f080609da045c0370556022c0ad83d31b31056e04582ab00161342045c08b02b62be40be81b3806e08b409b417d806e28f426a415b84de111c000811b0d36372a08dc0370c3a05f2045c15b0002022c208861b1dd5022e0ad808b02ee4a8c2618df30afe370c01781b30426099c12e811b0ade14cc61341b3806e05dc1b986d10845056e000815b131e3bdc05191a31de506ae10d8133806e187451181330fc5069e0758183806e2be426a817d805e0d6a0adc037000202f40938411001619e46e5815999fe3c0209bc0bd0862111c01b861d0afe05b492181f8824f02f457c8103817a00dc08184d50b0605b401781bd02f61712081c237014603948cd8dc681cb08dca9240bd806e00041558e3309a2002c6cc80a319fe38ba058c29116ee3c0204cc4210baa175c2f492aa81130d8c31a4037813200dc0588089011615fc91994a9022e05b488d82b7071a02f407284c908e615142fa954281cb446c0b692650a4a17d408040bd8a6e06e204cc089001602f40588089000219e404c818d1bfd02f6026879d013300dc05880890002022c9c9809529523bac1a3803c806f000405e80371ede02643ce8e108133002c04440378162022433c8089017a039401b800b1bd900de0728089016210b4081800b2726045c4ef8dcf1c2a002412b80371bbe05842134037806e110c0c080ab27de0262081c0e50162022470182571be6180c9ab880f02763e9479b92c71e05039605e80e50f3a3d82072c0890afe02c41f680e5082e4994240840681cb02c404490d30d2102f604480b1085a000405e957b0ae651244488615022e034e708905d1f4102f604480b10002002c33c861b00b602f4708836f0c5102f604480b10c36016c33c800b27263e5405e83470bee154477040bd868e3c52058c0b1055602240008e790afe10a48d188911cd502c60448001055602c432180bd0016369412e80e4817b02f4044943d02ba0aac05886432b3250d4972857f08561b24a069409247a055c37888b319f613240dc817b01a617146cf806f226a0bda069c089055639a472c867f1cda187c158870b18d102f605880890c8615fc137810b017a034c1f394352b32022ca06832502060aac7348da11c7e3964093867e82070aac9bd91971032367c17c8d9b1b32369c3df92ec81a7455c23780d2817b022436480b181e60aac05e8089001602c46ce40bd8556000472880890016022ca12869703fe00f412e8267043a09145ba4089855602242d88103087202f42e08158817b0aac08184390a1604dc2e080bc826f0004155853b09ea040c2c1869b2672))))) (q (q (q (ReplayFast.packedGroup 6 0x37600080dd07e20004075810795f2043a06ec00101ba1094320810681d7000406e8425081a03ac1f8831f0002037421280eb07e2045e1b4810fa1b60fd206ec58f000215d408b840d021e0f04ac881c1131e05940a883f509620374aed41178b120b22083c3c1017603ac2c495a10de2263c3b683710ee103ae00092a907ea43a4073c00102f6103405e841d1f0e063c25840bd800210340a584e10a2a157c1ef90e906f205ec0308f87131e055425840b5800202d42b283f703ba116405e84d501ce435440988110fbe401c000848307ee0d0c24f820f29da263c2ad829a81cf120c2b285af029648ea05ec0b508b200042b283f703ba181c014935b0686263c171849e816b000422c83f70b7602d426e9241087602f426a93f529ce127c2d7814522d102f600080b509ba0fdc22c80bd01ce127c1a185af21864492073c00108b202d426e80bd08f611041fb85bb248210ec2718b4a817b00043c183f6816b116405a84d5017a539c2d740bd89c2111441687e1017a09c421d40bd800243844c7910110160fdc11f80bd087a190475a83cf07ce430ca9e901d0b2a55ca05ec001088a138441188730812213c29683f700d21b3c30a817b066228b42d6847a816b116404bd10121f1006e222801a80db00042418424808300ec34d8001007600e4005840c8077000422c80f31bd236e402090f31c2200ec6ff806587d6096a020c58d08b100ee00084591b72113c0798de9007638441fe922c807700046dc926104a20104707803b00ab53bc439404180021e0c6dc403b800236e49308251088a185c30785a92a7a00de1f391cc806b113c0cb857b24be50cc49986dd04ca533425e836c804b428c01d8df3004a069402a8064802b00047658e77001f113c2168470800301b40008035001e005425c80371bd6488c8d18f5e806f000401a800f002a12e48cb86791ebd000600080410902005401b83d11026155c9ee808b8426446a020c001002a2be40078001089200d4020857f09ba2da485c40418116105c020800f002a000401a8037101e4a8c2e882f68083000400a843108da0f9c020408b802a4994000404184b600da017c0970571003e017800f002a000401b811715f2446c8618f54801f0004277856b002a10c4038800e805f000400a8431006e00bc31d816d02fa2302017c02f002b00540208037055611dca3e8f24808300541558001006a142c8ec85af094611442b580b50892477ca5f4015800200d415580152346028c7344015800210a401b82ab2af604bc972801507d6432c0918818802b0aac01b8001085204bc972844d1b42185c1fc81230739003e22883bf0946092c00780e7002a0b72017c117000300bc00082ab0082369401b825d0116046c733408b806e0aac000861704ba01046d2853b006a39dc22481070b5246f485b404180020aac29d80351cee20dc8ec861503be399a017c041006a0004045853f0a2215dc10580bd08b200bc00084a1131e0f5401b40bd8002022c29f80350a22042c01b819323b20f9c79284748117010405e800b006a00dc000808b1c1e19e467f8f9e811710b42b9817124be22441f3808b006e00046fa83c91c2502f6000800b0cf237a48cb8f5c808300dc00080410c3619e45bb8f5c808300d401b80010a7e144411e857706d2082c79884590942104401780ab050d00d605e879d008200d400082ab025a03ac29d83530b5503ae0968035022600dc0758041017a000415593392b4a390c72e81510c2e0e7c1fc837b215e1b541a484fe81d7010405e802f006a000415584391ca205749298e3a808300d49c98035005200dc00080eb0a7e04b42508127216a1204020935b0a3e263c36a8612824f044c01a40eb901e00d205ec0eb006a00dc00080bd08b242a45bb8474817b03ac09380bd026503ae0758127817a00d4223803700020aac09381391ca236943738e7b2152185c385809d1ccd04e699c8034825b13a42f987a90635049e01a800105564ce429d40bd84de00d41558127025a02f40ae800b04c6366a096c12704de0aac09c4127806a0004075812708b2123c08990b50259049e137869a81d74e4c01a40e782da571c2649264810315fc95182b6806b020401a80e72236084c0b680370b0e0bf41f38a4b08e6426c30a848110d9020604080e7006a03ac01b8001001637a47b5828081d700dc0008a3d19fe19e47ae4081806a039c21680eb01023d8ca9383e70c36022e01b800119fe185c2e18f7a8103022c075803501ce00dc0fa8cff0c2e19e401b80011f46186c7bd86d5010103ae073800b01ce00d407580370002384c30d861903f637d2075c645006e4cbc1f3825a81cf00d409380e7026600bc075814724a612520a3c03501ce022c95186c682672be401b83a70875039e04580eb0002039c01b412784de00dc2ed852d01d60cd4093412d84de1a6c2968037093e13a41294127806e09bc7df887d0f52051a075c0350a5a00dc2ed812702b21a6c3268133035a03ac2188583247a12040fc803681d700dc2ed852d01d600040964159806a049c29681591f2a000428f8153006e1b4431e898f047a0ed4a3893590616088433d4159884600da099c037088e176c000863b0a7e00cc01784310b0648f4a04848d026605644898ef5290d05669cd800922164f92099c0370c321b6a096c12d08b1) (ReplayFast.packedGroup 6 0x89c075417d8062071a0aac009012e055205fc639017e13720b9c47d180a1ccc6114165844a088c12b800901d503d6188828681cb4b3c72640d99b3e465c72c40cd9e5e484c12e8f9304ed0256a73801280e302ac241937921660332025c4810575004e038802505620254004801327122be4919804b043a3fac3ed87d107220712025c4b903e61252009c071012a009400980d9092a03d4025853e81b30024012821d007245f405a4013856209bc00980b503de0d543e6900f1efd01c604a8025096a43dc10e87db0fba1f443e180711fd2130a038c095096a0094188800921da48cc09d841103463dcc86c4025801210cc2ed807101ca175c0b281732952263c17b844f058e05f4300878d04821abc01e806f004a13c406c8df482fb50b4072417388aa0c5a0b2c0e50bae19a432c866d0cd61984004807105d2113c4c78243285a560a072c0e502ca13f44c7416581ca00242278d67001203942278a3901ca002427e844f079601bc0b289e5233227ec88d8a4b0b0e05b400281ff249617d44ec83a10a4a1ad4263854282cb4e2400440e5801210cc0b980e5281a1a0c01a40e5a95200240b980e50832040417b8009083200940b28df50d0601bc07e9135007a3dec316935117e5059601282f7083205940ff83a10012106434186910b1a01bc2f585e90abe3f4426980050d6a407a0b2c6430d210406925871d072e0292072c173295210cc03880e504f20bdc080803d02ca18fc07e806e82cb10cc004800f0b1619bc32e8923040d040621980710012113c15c864302010096012800881cb10cc0388009089e0ae4a5480e50b1a11c431f800908660d0c01a850081cb002422784330482190c5f985fd0bfe162c17540958686002602480092552090488d809481b701c403980ea817f00e4013400981e600240c0824f009210b4a548087007a054c0e481fa80135364004869b049d01b6188804b852243da004d4d90092090c0ef80492726083c01e842d006203e40fd92cd073200240b0842704a60fb4108404980da0374025802701ee025c07481ef0092084c121898f00d63dfc3ed87dd201e1f443e187e306aa0abc15881830052044c0b2827d2b12036c19c8323227e0792024c06d01ba012c04b80e900920794374801b02b5012604b80e900da20bc0c180dd0096050405f898f02d601ac1338048817f025c074806d105e060c05580dd2636012a036c04b012e03a42198241206e021c1e3818302a601b44c781e505620a0c066404b812e03a408d92330236025c074802701ee03740b680bf09ea296402580e6817f025c074816d017e01ac0f294a90306037401380f703de263c158813f04ce2ce49a98b52812f185c1a8808b03261b7c07b408b811600042168399012e186c072806721aa0a2c17b40e5885a022c04b861b07324e4c0008215041611141764097885a022c0a9808704260e649c98001012e083c10a844509c2441204bc42d07320004241809703f20582045c00101ca064c0e6817d0db208dc12d808b2995096e0c9800101ca0734033817d8002064c0fe81a70cf205f20fed3930c36093c10780ab090645040efc679027107360f381fb0c36192c0fe40e581ca064c5da81e681cb039405580010282064c2ed8bb5039a4c6c0d341cd84de07c40b581ff0367168459f40e5a72600042718193025a348c33c81b281174e4c33c812d07da06ca000c617000203940e6808b215d07360c9824f031a19e40d640e5808233fc33c81aa80030004951804107f2096a000c193000208dc07280410146466c0d640e581ca00060c9800103be028c0beccff02f9064e005802683034d8401340eb83020734075800b232e06920c0c2bf034a0fe4075844b03020b04a588192858303240754181857e06947e588130fa61b7c0c042bf801603aa15bd46b08bd0aae0398304854f454c03c42a588624912148d05721990a1eab88a1c850b114c0238df8800300041a6428180024b2213fc0011a2909ee0008e9c84ef00046de427180023b32131c0010ae9061e000818684bb000475f425780023aa2129c0011d49093e0008db084970004686421780023a3a10ac0011d19083e0008e828417000474241fd80023a520fdc0011d25079e0008dae83cb000425841df80023ac20e6c0011c3d06ce0008e86835b00046da41ab80023aea0d3c0011b6506960008d968327000470e418f80023a6a0c1c001084906060008e2482fb0004756417180023af20b0c0011d4d056e000841c82b300046dd415580023b420a3c0011da504e60008ea082670004760412d800236b2093c0011da9048e0008dbe82370004206411780023362087c00107fd041e00083fa81ef00041fb40eb80020fd2074c00107e1039e00083de81bb00041ed40bd8682009e009800101ba0f7c07583f1004e02f41da823f0df605bc07b942526b251c421a80e8817b00041ef80eb07e2263c00092a907ea08d401380bd102a280c52e9535096229a421240bd80020f3c83883e707f642a454286c10849009e00092a907ea0ffc2068027131e15a4aed841d0f2e064c8158a46804f000495483f5081a15d41ff83b5017a109401395dd06ba42a40bd841d14a20fec367929f20e102f600080bd01ce1b0c20e40eb80020f7c0758117000210344c790db00ce0fd421283d707ce0f22075c001020d)) (q (ReplayFast.packedGroup 6 0x3aa017c013005e022c075402f80260122003c01300de00d4075802f000e01bc009803501d610c40f48009089a0e94505403580de001c2be80130106029c214807503d200d401e81370d5a050c0fd40a78026022e05e921301ed01d6041806f000e004c214803500ea095a041c0130106022c05380190116002c053806f000e022c21481e90432004c0d381af025a05249b740a7810601bc04584290432004ca00916b025e0972045c013010603a405e940101ed020e03784ef000e004c52c942502ae01d40f2814f131d01d62f2800680df001c2be80130236113400680eb00de2fcc12982190026001c08d844d001a03ac037857d17e6094c02081f7156e073c0d5406f802609c4009800d21b603aa006c00d023500d6322852a800f001c01a803fa426010201ac013000e046c075800d8012022c1384007802613bc2b8800701b603ac0049265086205b4293911b005e4e34006836129e500be00984ef0ae24994240911b042610c40b685270da2002401f80e8800f00d4003806f005e020c03a8227014d01d62b8803516b21134017800700ee13bc06680e3072a01d40b7824c81c710a427784ce819b00d42269263052615c45ac80cd005e001c00981bf01c6106c09340e393ae0b9c09340a78ae22d640668013014e265a066c429089a13bc26384bb072a1482053c98b024e1d143958907130e04844ce408380de089c017800700ee092445b40758966104a017c571006a10a4003925f089a13bc01782b90106176432d80750dfe12bc1464083885211341638075895e22aa037c013000e033401a4019801609da003c035284a11342b88bf309de276c009809100160bc403a8083000e09ec037814f0065001e00c80070d6640a420d408385e20244214844d09de0ae4071830c80eb13bc2b889db00ea055c51440358ae2004c05e80f721b603a4a12842f131e00d40f293f5247a14bc0c18481020e05241f68676806b50949cb898e80270dac00994330af6061c0cb81c306ce00d202fc3ed226d004e0cb845500260dac4998e8b2865004e0c3836b0c9e0a5c0cb85770aa6128c1b5908b016a004c2308031232a1182009c36b21160e440cb85770aa6129425180130276017c05382db027a12f425f8082827b04ec0cb85770371029e1b581c280bf065c2bb94e906d60714845845511d2029c08e83030279004e14b81970aee154c252913d09f213ec3b394e906d6422c0e2818708aa14b4009805f11d2408405340138c4e18742aa801322d2168a02fcb73178a2d045ef81b517ba126c5cd81c90ace017c42b8ba311120d6417782cd12ca2f6a0e4c72b0e662f6c5d4868504d906d639281b525aa159a0c3c187038b042c13782d50387065c22a81c8814f029c172418783860dac0eb84a3038a15f438f908b032e14b4101839103fe10148618bb916e22ec45d7856710ae215444487c917e20b0c16281868407075c0cb857d29d2115425f933483af065c2be94e908aa4cd40cb857d0aa61c4c22a94e9126604320e2c1970afa53a422a9433266a075c7b88397038a154a0ebc57d032e53a40eb84550689071625e85448387070c25981970afa53a422a933483870dac912857d032e154c3899391286506ce2de80b90d4e10420a3c1230e160562084c1091cfe13b40a381b30066080c70b844f01924ff47de410989da051c0d980330406385c0fa81091e2e186c1a1806f1e9608741588311038607120d9c2431cfe080c70b81091e2e051c1a18f4b036604fc0128bb51f7906ce1218e7f040609bc0ff8e1703ea096c037802502d606ca12dc22902123c5c0a382431cfe0d0c7a580ab09da080c70b81f50cf23e9c018877c8487080c70b822b22aa042478b814709da052c05c90251f71080e1018fa7028e00e40c68032840713b40a382031f7a10ac9b18251007200cc911940b098a39fa101c4ed0486051a084c14709da04247de82031c2e090e01c9363294a00ca101c2431cfe04247de8203211e3e9a121d39309d904262768d8f1b22051c7318e170406042401991f71f4d04262768fa7028e113c91690f30c861334084420389da051c83d84ed028e4e4c73f8a2d0322113c02395b724c2363c7de858d01462b5c9d18fb904d21854101934900dd09060458215801209da108c2f92242367a056c5870159082e2278690840f113c9e14203876656d20efc55f2b8907260528b2f04c906969da839309f5067e87685fb03522e92077c0ef2b1505e600481a482bf10b4227819f276a057c0bc80a4822f162c0e9409181220724226857308e2042c215842d0b96077c08b80ea83bf0b5c16585cb04de080c32f842b0ce207242ce840f0f0616e404883d904be12ec2ae4117822e500413f41c982160b5c13782d504ca199c0ef826f0b1a0b54336871d01220b5c165936304060724105820704ea30f43028c3884172f145e18605179507260ef866715ae4d8c0e48ce723ee35c20e4c1df26c619cc16c866715ae12ac048858d001e0b54336871d088a0b5c165826f04060244311866503ee33540e48ce0840f32b4659860b1875077e13782d505ae09ac336871d01220b2c00581170cce080c31181f717be2f543058b8c83a319e40e8800b0116465c13b41d181160972093d0db024d073600581ac839316b40e841c79a4611da0d1c3ed2249004e81b80128303) (q (ReplayFast.packedGroup 6 0x1f7c060802f0b5e02d400984632a1900ae19080a700c2004c05a802b2ac6212c1c8849109a900ae030801300e602d40538235005e035484b83e721860fbc229804700550186030808b0856029c11a83210b22038c02086f10196502489080db212d038e11a8fd701b70fac0e781ac8197164437887732a21018604580a7046a048c0658417089611340d681590ad201041f5909700c204ec0c4812c8197022c09180c900a2001c07e8158814f00bc07585af01170c842278073085600bc04580a7019601440ff86970452188c06d863f048a2e0206dc02f1b4e36ac063870b170e2f7c2f88bd2819b188c2d683eb0b9e45bc43040cb811600bc0538da7089e01cc21590f30c86007491683fd0b1636842db85ed1b55029e045802f014e1aec6ce40a781161e0c01782548117113c04580c900a1022e13781ff01160f9c215943e811701d41e7807d102a010450195da8107113c09d8387031606c4052893300225284098407d8d06188c2158073000e113c06391991dfa0f9c11581f1079e2df45c388632056179c3048d65057101d6028822b00fa020c0208c9d00e9020e1c3909680eb014403a85f50b0e149424083cd0552204a03ec44f031606c405289330022528464e813080eb0144215858d27ce566c0d6950302f101c62c286f101dd01460388051049e10ec227818b036202944998011062a0992038c0711bd20144127843b089e10ac0178d9d007a061403a93b51bd61a0c03e803280eb03c40ce838f014901c6028824f204a10ea028c05100e237a421d807502ea370a03ac43b049e113c1e58033005e367405c80358df6113c1e580730856001c2c38efd02de031c01a94fa80e310040178d9d070e41f2028cdd3005e367401e818501aa504a017c02f01160144053842d089e01d46f68025019637a410e80711b8640d46e982091016404c8388de480e300bc0538075011601446f680250562032c6f480710105032e0178051014e01d46f6808b004a0c84227880f1ef2370c6e9813f01560c4407c821d005a407c050825102f60492053c051012a159203ac08b089e01d4049c19f21e501d6045807500a22dec70840758a0602d49c980510126373c03a90d48127140c05a850d011501d6028880b2202019e0038e1480a3022c01780670876113c04980a707ce014403a817729e24ab2053cefd0115014601780670876022c0498321089e0f24028902f0066185443f4093805e019c21d80a7019600bc0338de90876022c8b3881310221f7c803809300ea4a4c90a8deb02be374a049c08b005e019c21d844f01260014a57901e819700bc033808b07ce4abc1be4067811600bc06580b500ce186c03a4067819602d49c9842d00821b6405a8067046e0ca4a65886507ce440492f8dcc8197022c017880f254601d45bd808b09aa05fc00383430f9a02fc060c849093d029e9c98dc281070d0c6e94075822a00f2017c02f010609bc03a8565042a028c0ff85a11c0603b42d681f11799020e041808b8482004a041c08300ea00bc1378efd03b9020e1f394b280eb02d4017939300ea0104041827705e604b2041d393085a00bc22783430106373c6ef805b02d64f4c0bd8a651ac22092041c00706865174041800705ee08b4222910481070d0c2279393012605ac00293d3203e05ec1288083011644cc506408b9bc23e1c6e840838c6629f203ac0b500824e4c017807504ee019c0964075885a09bc190802f048e021c0a98fd1000a4e4c22789d9014209440d4800f254e18541f38a7d0ab100be1378077005e05e201ac4c7066d00be0128075006a025421980410106355c0174083886640d4114920507d603041f392af1b8d01d60128035012a113c1148041041245ca01ac09504523bf41f39204805f06346eb4013804e03da003c013010600240758075014e001c045812d27ea0e1c01a802f2a0607341fe86b8814f00d4009808300124624075408b800e004c041800901d600bc215857b089a2f8423640358026020c00480eb005e00d4003800b049e0fe40459125041d022e0098035010600bc005824f001203ac00393f503f6051400482a701d5020e0418013006a00bc005824f011604e433c80eb07f2029a045c083006a004c017800b049e022c0fd800707da032c075939303fa115c10740cb810600d4009802f0016093c1f680a7810600d40098257000e022c0fd8227028a425a045c007006a004c0418257005e4fd4045820f01d6120c05390d70f2e40ac005852f049e2a3c09c40a78026022c0c040838026020c04580eb27ea00bc003800b0a5e032c05382168197032ca7f881481973f2c86a812c814f00640d1825c811700bc2168398810700bc0098083031e2ed400581e68107029c009802f01064e4c07594010115029e009802f01064e4c075808b0466001c0a2807f0f2e40ac089909720e2471c1f3868f0399022e009802f01160fe400c408b8026001c0178083272603ac0a2808b0902006408991752b4e0972045d39312a603aa041c02f0af6001c0098083042e120c0a080ab011603ac9c683e722ce4854532881100b605ec3d7816b2106032a045c02f0026020c0038217260a0062041cbb5005e004c041800b0259020e1798006806b00bc01a940d002601d4037824101d501d6005802e80df436c13b4035805e5034009921303a2) (ReplayFast.packedGroup 6 0x4e003804902b601bc073870b00ca060c030805101d6009c08d8583091a01c4009898f02de46dc05c8ab28027019403780490026039c06e8627030603ac03580ae80e30e4c45986310e36530c0de82cd02de0af419d4013802601c407d8263021e014403080270236123424391af0b0601941da816f047e1becac18373236e06ec462880080270184240804901d6004c1fc83cd102a280c03286e1030501c6009802702360184028815b00de039c2c183f90e1601940c18481085e012407580b703ca055ca0491b71166263c0a48b5f09922c72037c04901d601940c1802702360144378842f0b12502405c8061090224e40094061804e046c028804901d6160ca7d898f00ca060c111806080cb009c99c811a80c3009c08d858300a253ec4c7842f247a07940ad84e900920fa40754051809203ac86d80e8804f009c015404b84a2139a020c6432b32001c0b8801b0afe002407583f900e203bc09988b3283d00ee117915a8057006c015802fa42603aa015c0492726002404b801b042e13dc40580072202055200dc01b005e09dc0159479049d00be025802b00c2014c01d802b003600bc0208ded1bbe053c02d4041805e00ec020838700a201fc3cd85570c6e00ac878803c805f010401d838700c2059c01d8051005e00ac00d8249154d0106020802b003637a4708948d0076014403d4061808200ec02880070036018470a8e111b9e435c880879280c3018401d804100a200ac032807f0f36155c878949b1bd10196030803b00820144015802f029602e459e818b24022d24516869880c300ec0208051009600ac6e58dc300c22d242ef8dc710de011c50189cb03620e1a030c02b0c5e370a020c04b01463bf41f3857f0852113c2388615008200ec028902e808300ec015801b1bda540c701403b805e01946d5803b00c201049788da48083001c0178da709c2006c6d480651b5601840208d990056367410d804b089e16441dc80671b3601bc898817b014a28b41288da1087e43fa037c02f003636a40158d9d292e1f12033c18b0559019601780411b32006c6d4802b1b3a086c0038da7009601946d286d3221a219443593f9200e368450c8047028206c46cd406580963bf41f3802f003636a401594b31b39018601780411b32012c0308dab00ca40940178d9f1b3200ac6ce80071b4e006c6d48d9b042213a4055831102561ff41a54065805e367c00d8da91b561b540158d9d0c66086c0038da71b4a13840a6855f13ee4722030c065005e01846cd802b003636a46ce821b0096113c01d84290b0a18d43c786bf24022d241f38da10b2e54f2032c02f00c2366c6cf801b1b52001c6d38da509c21b64017801b1b5200ac6ce821b000e369c0c58a2d1b4210fca474061805e367c01580411b3236740038da709d202ac188813f02561f143ef82b4808300bc03080411b490186017804b02ba366c214801b1b5200ac6ce80071b4e43c4432888100c10106017801b1b5200ac6ce80071b4e43c488088648077010408c803a80c3355c6d04053889e04140d8818b1c79010624080070056006c0178deb1b3a37b42228053010a0102029c4810056001c6f584450056093c0038deb0876409477e8dd307ce514431040518056006c1138384807700bc00d8da90056367424081f88057001c028801b005609dc2b2803b1c22380c70a95771c32187c2d690251bbe13a402982511ffd014e015801b0aca09dc01d8e11204a377c0288e03089e00bc6d489d9014a0044002802d02f6535ca0a89cf1b9d014600d802b0aca00ec0518e108077006c0158067003600ac01d8e032202306201dc44509c200bc00d802b1b5209dc930825127e100ae0178007005600ec05a805124c2010412890db1b4e111430b84e115ba47ea028c007005e01446d38d1f1c01014601d8041016a0144846954d07ce549c68f8e0480a300bc0328da0807700ec030825100a2006c0178647085215fc44890db00a63682030c051007618540158007005e498402589d91dfa00b41f390db1b4e36ac6d084450e1616b491f90ca80a300acabb804b805e16bc00d85d28077006c0178607233200ae01780eb00de006e003804b00361a0c01d401b80c200ac020805100360562015c075009600ec31f802b00fa069c11f821f1f9e01ec0f5879b2ae61f7c503407d8b1643ca03ac04b007618fc215802b005e03ac6cf844f0de601f403a823f04e60edca68801d28ea175c100830921d501f6017804b007610ac075857903a601d201dc007005e00ec6d5804b01d6187c22780611b4a00ac6cf842b1b4e1384385855f00fa190c11f8ff3003a0f9ca138251212237e443a802d008e206c8658da080fb00bc01d8dab0106369a01dc03b0246001c0ac807d010703f4028407d8076048c00381470c3e00ac0d3804b0856190c11f85a5043e307201dc061007601f4028804b010645a203ec50d009501d6079805080c3012c215800700ea02b420b84df0192014403086a502b10186025842b00ea02b420b80c903fe01442c394fb090213cc37d8007005e1a0c77e81010c46131c1f380611b4e1a5c6d583b10e162f8c39b852880c3012c77e83e7085601d405684170192018203ac04b0b0e00ac01781a71b3e3bf487983e700c301440ff807500f9012e015898f000e02fc05a86fb02de012c1e888131016)))) (q (q (ReplayFast.packedGroup 6 0x528a02ac31109d208343ed87dd0fa21f0c09481cb127d012625384d9027e075200fc01f138900be00080150b5600bc003850b009213440558039003611dc21f84e9006243ea024c47726721a5400080270b6200e400d87cd0dbd00be00080150b56009c003850b09d216c422980472b6e0074516802f0ab6163c2d1870b0c3237e2017c001004e10dc137810b000e142c0c885b100a2168c318955e804f0004137810b012a001c013802f0b460f042c7804908ee429c93086b1075101260008095002a16ac003850b09d200e4691801a805f009c0038068804f000404a80270a7600542d580070a1613a430a86410b461c2c2af8049050a11da013c095005e11dc0248001004e106420b8039003602540178477006200542d5800728b6263c02a85a314b205a407c84d0804f000404a802f08ee10bc0038039003601542d183c113560404388802680ab44d4285404980020254003850b0072006c32091350b4500be0058001085e005413780950b56001c28584e9088a10dc0858453008e429c5169261003a51841dd817b04a2009c4d585a30e1600bc3088df910ee156c42782cf0a920a2404c811d092e0ae40e083e50a3a4564a1b402f800209bc04a810b214e0eec003842f08a6011ca30802713561392013c00b0e3a1b141ba4015804e00040178055002a0194ab1850f0316263c111804880ab00040178b28804f009c000404980fe027c0004041815216c2013c027002a00e400d800706864cb428585a3226a11da017c007000200540178593016500be0008015004e00e400d80b300020adc89a85988057116c244856300aa1b92013c001004e16040c581572175009e00080150072006c0138641000e062c99683c10b1e06f40338151131e00ac1b2856302fa1532013c00104de042c0c583c10b1e047ca9881bf004e0432015c00100ca005430a803900364cb401584110a7611d48ce823a8057005401584e12692142a015c001265a005401c801b2692071a013c001007209841d78eaa802b000400a957700b900562c68001002a3bf4003806f00ca00bc024802b004e113c00e847300d61c6c0388ad7145a49842d9915905120a3c32d86690dfa50a42d38492802b0004024802f00ca0f9c1fe802700e6010438d801508ce01bc01c801b00e2058c368861526623f2a038c001007201c400d407380020ff401c801b0afe01c69fe810280df00040058065005e0124227802b004e01bc03885730afe133423484650e0e01ac068862b0a9501c6005800100de0ff41f38065005e0124227802b004e010438d801508ce01c438382c7267e18d200ac001089e00742db926300d64234340801480e300042279165000201bc1fe83e700ca012401c8071211a0362038c0010082009c38d8065005e0124812828f00e201aa037c00100ca00bc024844f0056009c77e80070e0e1634239806b00de1c6c0c580a5051e01c636a8289044a05ca037c0010072006c9fe8e5c80d7000401c801b27fa39ea032c343000100be0008343005d013e08b8000807f000422780a1014a00141448fd0805f1634000850300ba001c0248091089e00fc0158027003a00e400d871b005e013c83482e50cae198c350946b0dfa167403286d300d60a540fa888a80d71b4c3508caa80cb000401c801b27fa01868cb8e6c805f140c003802700ba1c6c024802b2746018432b86610dfa000435085030072006c017862b0da63334658872b19a10186000844f007e00740488027009e0b9202ec001000e0244227803f0056009c00e86450b16014432b86612a62514c2e3404f8002062c2c6890e809300048128001004e00ac024805d0122113c01f801d1b12013c7dd8645000e0142027c71f009d017600080390036156c2b9857f0b163edc7dd861f226a1c2c2228fa115ae017451685a9092e05ec05883308093001c000804f0b161914048844f007e00ac013801d00a201246c6405185ca0ef4358916080930004270804f2a4e0ff40248039003600ac8708d2300b635d4059404f800202440158027089e007401c801b000e062c996858d121e45146ca8d75226a3632024c0010122113c01f802b004e00741a1818b0b1a34244f54041800215cc0d2403f8002010c0cd80a0805f04246bc82991b1500ae2868000804f00042278261033a029200cc0010c2a00e48e680d2801b0004216800c8027185453286ee801b4ab45bc8086801701cc000c013001600040099393005d000600c8001001a00fc0754019832600aa004d1970035000600980090002190c2c3941117e60f9c2258a45008220640c9944f0035000600480070a06004c01380eb254602040aa8001042e006402d804f031d009e01380131e5e484c0e640278146004a004c009004e01240758af922fa006a024c0090092009c028807707f20a02028c00b002501260048049004e004c91a800b8016006a024c009004e004c075809715f2006c0f78679019a0972013c213004e446c07540278432084c12b911b030100260038013001203ac0248193003601440b0806500c2009a032c24b0026161c00480eb0852019409c844b07f24f9c047835f090207eca7d841f007901961f680312256023c061909680c3161ca7d943d0d79014600480eb0432064c00d8009246a03aa024c0130016083c00480eb2312006a013c1650079) (ReplayFast.packedGroup 6 0x240468095003a000c02c80b900f200240258013208e0152009c019011a10bc0558093277e0292004c009000e023421780190c6a175c2ea84f500c2042c23f894505c202ca004c08d012a00740018059000e00ac048808b02ae01548ae80170b0646dc0ed8149131d000e04680bd003600a400184f10039000e05e801b000600248c4803e801302f400d80190026008c0b38081131e094401d802302ce263c003800900da438402a4023817a008c08980df055e006c1fc80a3043e4b9a011c0bd000e00a4011808500de02cc03485a30a7246c2011c4810052000c09d80d7019e008c23b90c312a5008e00980b503c2008a05ac013003213aa042c481016a163c08981b9251e0024014802b082a001c4c780bd0036000c49c84770b56142c042844504a2076205ac0bd0036001c004806d00aa0fe414583cc80130024046800702d20ddc059c08d00de01a40194009801200a4247808d054605a41f78f7507ce01bc03491b10b45014e10e898e805302540464009811a10bc0b48007091e160c0899517229656e429180292642573a001c0bd00110006000800300a502c600182f4806b00d400040af80060392056d441000102ae15580008153000c34d40a78006122a052d4b90001028e001839081431a0c000409f92de0002005c00b03c5026e0018778812f4664000403d800600f2019c0030065024e90d800081235434000408f80064abc000408d8002000c0ee408ba9a60002043d2a7000102169308000810737e40004081a03e000203fc0031e41011602280008087010c000407d80063c6a03dc0031ddd01d60018f6e80e7000c7b0407180063db2037c0030c9d01b6001853e80d7000c69540678006353a030c0030a7901760018eea80b7000c77640598006130a02ac003097101460018f22809f000c78f404b80061252024c0031eb9011e0018f5e8083000c773403f8006118201cc0031a91008e0058022806f0294000402f81420002016c9d9000100ae0c58000805306440004027832a000200fc0031c99007600184388033114c0004015889e0002009c0470001003e0018648801b002c06340038006087c00190db0002000c01c801b22aa0004006844f003a1634064802904de042c0018015027602e4007805b028634e477081112289003e0008003002a02e409d800d089e00742c680c9005209bc08595a51a4a25ba006c001000601dc00a800d08a60074023946128d609bc085804b04b2003c0d9926104a22fe4001400f800209bc08580c4801b000400a8039003600348cb8498801b0004007800714a2000c00a80390036004c09d80b9028a050c4c783b5047e068409a8019289e016440e80fb109e07040db855b0b0605ec0068511254a147a00cc485267211d2009c00714a2004c003848909d242640014013800200e4004400f8002001c52880390036003c8cb8562801f000401c801b0006005467f86170472122424c94890bbd00362df851109d21282001c001003e005401c801b00060034007842b0c8643cc0098e4527ce15fc73487951ced004e000801f0d76003e0068003004e001c73e400d8002000c013801f002a4e4c006800716f6186c78a8f491f6e01b402d400d912e0002001c001003e113c0158093000200ac00f9393085a009c2278039003600bc01b800f08da1854006803f07ce04ec0bd8041002600640168001003e4e4c013803900361bbc05580030ca90066000801f13b209445bd80188083000400a80390036417479b4037800200ac00f844f006e00340d4803e806f000400f820b005500be015801f085a00bc9f38001145a113c0d4800c805f00ac00f842d112100ae0008027003e00540158445005e391c73584e915ae49841fe85a904a21634239861523f500be000850d003d00ae0008027003e005401c801b005610a421581991cf100ae00f804f000200ac00a8039003608c4724402b800200e489a801a804f000400f8029004e185401c80a9003500a6000844f0565009e000801f040e000400f826f0216113c00e8039003610b40139145232e0e2a013c01f0b1a000400f802713b2094401b8472804f0eec013811d0002007c14f809b0b1a06fa013c001008e007c169844f003a09bc08583bb05a210b4003803900360c242c680510e360cb4030401f800201040138015003e00a425683650092263c0f6823d02d64d6c2a68087000a120c20580a1040a0a6a014c027008200a402a801f000e185400a82210056144425084e9005d00ae11080070c2a00542df802b094e00be22291e48057000411082b7000e1854137810b005e263c0f6823d02d64d6c04380050816518400e901f228a09447c2896f294600ac55383e10fb205042d4887309b20cc4265401f8002001c951801f13c90156000822100723f9c00d4041800200e400d8029004e1854020402f844a03d2014c027005e00a49ad804b931e012600080390982006a014c001000e09bc0858015000a00a400f92a3076a05ac11e829d0542021c20580a102f6012c2da84ad0a9a0d94183855b1049007e0148015131e01540008049131e00a401c801b0442019c02e806b003d017600080150072006c02e849880d70c44274935d1a41019e242805d87da271202ac4ad0ac207cc2a64049800249841288a2d02f6263c01480150442012402a84b5011a)) (q (ReplayFast.packedGroup 4 0x4ec17d822714f2038200bc02b1005003e00b8051028a003c08980030b1a001c0b383e3251e530c9428032802f138408980030b1a01dc00a810b002e04ec04d814511924a3c03583ab0066027c2af80450c321c2c0414017a10241c2009c003012e029c16f8e60801f4e5c01e40098012003c009800700e1004e0098003085200542bf90d308e1004e0078007008d003e8cb80090092000c2bf8445232e004c00f80030012012400a9263002e003c0018429002a022401287f300f9004e0018009232e0124214801524c6005c01980390176042c03b8019013218d4057801300f900660018009232e012400a9263001e005e0018429002a16141e58087088a01cc1f38fcb2aca202ca28821300fa0a94113801e802700d407f803c8013120c02680070012011c1f68031151e20543c880b100ad00260018013085a0194004807d015a050490a8f7708f200f41dc80328013004c032800309c2001c241801507da00c421f8a8f00be202c0048479250e00cc29a8a0d0c2a0272009c17d260a007a004c14100fa4fe403f4003817a0024036808d0036025400e8003260a0162004c08d012a0074001805900360024009803f000e160c02a801700c600644058a8f090253ec02940198096220401f40178012012c009803f000e015427486a88027) (q (ReplayFast.packedGroup 3 0x4020800700b610fc002805d09c21a1a002c00900020104003805b0006005400283cb226a00ca002c009000201ec00184290012000402083ed002a15fc23886152a5500060038013000a011c0388007000600043ca807e800b004c0018005014200cc00591350091002e00280030b1a00540508033000e10ac00681de800b004c001858d0226005c002807d24a20122002c0030b1a044c00b801502160fb421f800f00ce01d402784e9000a009c0058011028600f404f928f008a00cc8f5802d10e609443724011804201d2005c07502760082002c1130006163400a810b005e00dc0dc81bf0022001402183890016) (ReplayFast.packedGroup 1 0x183f929620002001c0a900350006000800307fa023a000c00300024e4c00240018002465c00f40058012465c02040018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33964 : (runProg 6 (evenMask 217) (s33964,get4 s33964 0) p33964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h38 h52 h55 h72 h80 h82 h85 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u52 (R u34 (R u18 Z2557 18) 34) 52)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s33964 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4540,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u108 Z1853 108),(R Z5458 u50 50),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2804,Z6851,Z2804,Z2804⟩⟩,⟨⟨(R Z294 u72 72),Z3840,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1224 u8 8),Z4696,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2117,Z5737,Z2117,Z2117⟩,⟨(R u57 Z2953 57),Z7035,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4084,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1424 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z6072,Z2325,Z2325⟩,⟨Z3207,Z7259,Z3207,Z3207⟩⟩,⟨⟨Z739,Z4310,Z739,Z739⟩,⟨(R u27 Z1570 27),Z5323,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2473 108),Z6618,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3327,Z7704,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4580,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u101 Z1901 101),Z5507,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u55 (R u52 Z2865 52) 55),Z6893,(R u55 (R u52 Z2865 52) 55),(R u55 (R u52 Z2865 52) 55)⟩⟩,⟨⟨(R Z348 u72 72),Z3885,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1253 u72 72),Z4732,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2198 108),Z5785,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7109,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,⟨Z1500,Z4959,Z1500,Z1500⟩,⟨Z2376,Z6211,Z2376,Z2376⟩,⟨Z3265,Z7338,Z3265,Z3265⟩⟩,⟨⟨Z766,Z4390,Z766,Z766⟩,⟨Z1628,(R Z5357 u50 50),Z1628,Z1628⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),Z6722,(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,⟨Z3384,Z7784,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,Z4618,Z1137,Z1137⟩,⟨(R u55 (R u37 Z1970 37) 55),(R Z5573 u50 50),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2900,Z6924,Z2900,Z2900⟩⟩,⟨⟨Z471,(R (R Z4002 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1358 u82 82),(R (R Z4797 u8 8) u72 72),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2260 108),(R Z5860 u50 50),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3137 121),Z7144,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z678,Z4204,Z678,Z678⟩,⟨Z1516,Z5084,Z1516,Z1516⟩,⟨Z2403,Z6450,Z2403,Z2403⟩,⟨Z3281,Z7376,Z3281,Z3281⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z4448 u50 50),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u80 Z1652 80),(R Z5397 u50 50),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u52 Z2655 52),Z6748,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3445⟩⟩,⟨⟨⟨Z183,Z3794,Z183,Z183⟩,⟨Z1182,Z4658,Z1182,Z1182⟩,⟨(R (R Z2035 u8 8) u38 38),Z5613,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2935 121),Z6989,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z509,(R (R Z4038 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1390 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z5994,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3186,Z7185,Z3186,Z3186⟩⟩,⟨⟨Z706,Z4262,Z706,Z706⟩,⟨Z1541,Z5165,Z1541,Z1541⟩,⟨Z2443,Z6515,Z2443,Z2443⟩,⟨Z3305,Z7657,Z3305,Z3305⟩⟩,⟨⟨(R u91 Z977 91),Z4500,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1814,Z5415,Z1814,Z1814⟩,⟨(R (R Z2777 u38 38) u53 53),Z6778,(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4548,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R Z5467 u50 50),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,⟨(R u55 Z2823 55),Z6858,(R u55 Z2823 55),(R u55 Z2823 55)⟩⟩,⟨⟨Z298,Z3860,Z298,Z298⟩,⟨Z1231,Z4706,Z1231,Z1231⟩,⟨(R u108 Z2147 108),Z5749,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2975 121),Z7045,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z593,Z4096,Z593,Z593⟩,⟨(R u91 Z1429 91),(R (R (R Z4890 u8 8) u50 50) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2339,Z6092,Z2339,Z2339⟩,⟨Z3211,Z7267,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z751 80),Z4340,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1584 91),Z5333,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u80 Z2477 80),Z6664,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3341,Z7711,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1106 18),Z4590,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1933 101),Z5537,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u55 Z2869 55),Z6901,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z406,(R (R Z3976 u8 8) u72 72),Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4758 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,(R Z5840 u50 50),Z2207,Z2207⟩,⟨Z3052,Z7115,Z3052,Z3052⟩⟩,⟨⟨(R Z642 u5 5),Z4144,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1504,Z5002,Z1504,Z1504⟩,⟨Z2380,Z6232,Z2380,Z2380⟩,⟨Z3269,Z7345,Z3269,Z3269⟩⟩,⟨⟨(R u80 Z807 80),(R Z4400 u50 50),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1632 u16 16),Z5369,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2594,Z6728,Z2594,Z2594⟩,⟨Z3390,Z7795,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4628 u50 50),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5580,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R (R Z2907 u116 116) u119 119),Z6931,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R Z480 u2 2),(R (R Z4010 u8 8) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u27 Z1377 27),(R (R Z4802 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),Z5864,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3144 121),Z7151,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z688,Z4220,Z688,Z688⟩,⟨Z1520,Z5090,Z1520,Z1520⟩,⟨Z2408,Z6460,Z2408,Z2408⟩,⟨Z3288,Z7389,Z3288,Z3288⟩⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),Z4460,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5401,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2665 52),Z6756,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3460⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3813,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4666,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2054,Z5649,Z2054,Z2054⟩,⟨(R u121 Z2939 121),Z7004,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4046 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),Z6018,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3194,Z7230,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z710 80),Z4270,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1546,Z5177,Z1546,Z1546⟩,⟨(R (R Z2461 u16 16) u44 44),Z6531,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3312,Z7664,Z3312,Z3312⟩⟩,⟨⟨Z985,Z4512,Z985,Z985⟩,⟨(R u34 Z1819 34),Z5424,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2781,Z6823,Z2781,Z2781⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4558,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1892 101),Z5493,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z6871,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3866,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1240,Z4716,Z1240,Z1240⟩,⟨(R u108 Z2159 108),(R Z5774 u50 50),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2979 121),Z7052,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4104,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u21 Z1455 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2348,Z6138,Z2348,Z2348⟩,⟨Z3241,Z7280,Z3241,Z3241⟩⟩,⟨⟨(R u80 Z755 80),(R Z4348 u50 50),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1591 91),Z5338,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u80 Z2481 80),Z6688,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3359,Z7724,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1110,(R Z4598 u50 50),Z1110,Z1110⟩,⟨(R u101 Z1940 101),Z5547,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2873,Z6909,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3984 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1324 18),(R (R Z4766 u8 8) u72 72),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u108 Z2252 108),Z5848,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3097 108),Z7122,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,⟨Z1508,Z5058,Z1508,Z1508⟩,⟨Z2385,Z6260,Z2385,Z2385⟩,⟨Z3273,Z7352,Z3273,Z3273⟩⟩,⟨⟨(R u80 Z816 80),Z4426,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1642 80),Z5375,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2641 u116 116) u119 119),Z6736,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,⟨Z3418,Z7809,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨Z1148,Z4642,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z5590,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2911 u116 116),Z6976,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z497,(R (R Z4020 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1381 91),(R (R Z4813 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2268 108),Z5871,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3158,Z7164,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z698 80),Z4240,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1530,Z5100,Z1530,Z1530⟩,⟨Z2430,Z6482,Z2430,Z2430⟩,⟨Z3297,Z7635,Z3297,Z3297⟩⟩,⟨⟨(R u27 Z941 27),Z4468,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R Z5405 u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50)⟩,⟨(R u52 Z2672 52),Z6763,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3818,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1202,(R Z4676 u50 50),Z1202,Z1202⟩,⟨(R Z2061 u72 72),Z5670,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2943 121),Z7011,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4062,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z6054,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3198,Z7237,Z3198,Z3198⟩⟩,⟨⟨Z714,Z4288,Z714,Z714⟩,⟨Z1550,Z5198,Z1550,Z1550⟩,⟨(R u80 Z2465 80),Z6582,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3316,Z7677,Z3316,Z3316⟩⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z4522,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1825,Z5431,Z1825,Z1825⟩,⟨Z2792,Z6830,Z2792,Z2792⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1098 21),(R Z4566 u50 50),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1896 101),Z5502,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u55 Z2861 55),Z6882,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨(R Z326 u5 5),Z3879,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1249,Z4724,Z1249,Z1249⟩,⟨(R Z2193 u44 44),Z5779,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7062,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4114,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1494 u85 85),(R (R Z4902 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2354 u38 38),Z6168,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3260,Z7332,Z3260,Z3260⟩⟩,⟨⟨(R u80 Z760 80),Z4360,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1598 91),(R Z5346 u50 50),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),Z6714,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3376,Z7771,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z1114 18),Z4610,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u37 Z1960 37),Z5567,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u52 Z2877 52),Z6916,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z455,(R (R Z3992 u8 8) u72 72),Z455,Z455⟩,⟨(R Z1354 u82 82),(R (R Z4786 u8 8) u72 72),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2256 108),(R Z5853 u50 50),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),Z7137,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z670,Z4186,Z670,Z670⟩,⟨Z1512,Z5074,Z1512,Z1512⟩,⟨Z2392,Z6284,Z2392,Z2392⟩,⟨Z3277,Z7369,Z3277,Z3277⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4438,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u80 Z1648 80),Z5379,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2646 u119 119),Z6742,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3437,Z7836,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3762,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u21 Z1160 21),(R Z4650 u50 50),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2028,Z5598,Z2028,Z2028⟩,⟨(R u121 Z2931 121),Z6983,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z504,(R (R (R Z4028 u8 8) u50 50) u72 72),Z504,Z504⟩,⟨(R u91 Z1385 91),(R (R Z4822 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),Z5958,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3178,Z7177,Z3178,Z3178⟩⟩,⟨⟨Z702,Z4250,Z702,Z702⟩,⟨Z1536,Z5127,Z1536,Z1536⟩,⟨Z2434,Z6492,Z2434,Z2434⟩,⟨Z3301,Z7642,Z3301,Z3301⟩⟩,⟨⟨(R u91 Z967 91),Z4482,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1788 u33 33),Z5410,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6771,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3519⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3823,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1214,(R Z4686 u50 50),Z1214,Z1214⟩,⟨(R u57 Z2067 57),Z5713,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),Z7024,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,⟨(R u27 Z1404 27),(R (R (R Z4862 u8 8) u50 50) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),Z6068,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3203,Z7243,Z3203,Z3203⟩⟩,⟨⟨Z722,Z4298,Z722,Z722⟩,⟨(R u27 Z1559 27),Z5317,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2469,Z6600,Z2469,Z2469⟩,⟨Z3322,Z7697,Z3322,Z3322⟩⟩,⟨⟨Z1021,(R Z4532 u50 50),Z1021,Z1021⟩,⟨(R u52 (R u34 Z1834 34) 52),Z5441,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨Z2800,Z6836,Z2800,Z2800⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3615,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R Z1040 u116 116),Z4542,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1862 108),Z5461,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2805,Z6853,Z2805,Z2805⟩⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1225 u8 8),Z4700,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u34 Z2135 34),(R Z5741 u50 50),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2956 57),Z7041,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4088,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z6082,Z2329,Z2329⟩,⟨Z3208,Z7262,Z3208,Z3208⟩⟩,⟨⟨Z742,Z4320,Z742,Z742⟩,⟨(R u27 Z1571 27),Z5324,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6620,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3331,Z7706,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1103 21),Z4582,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1902 101),Z5508,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u55 (R u52 Z2866 52) 55),Z6896,(R u55 (R u52 Z2866 52) 55),(R u55 (R u52 Z2866 52) 55)⟩⟩,⟨⟨(R Z349 u72 72),Z3887,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4733 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2201 108),Z5798,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7110,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,⟨Z1501,Z4975,Z1501,Z1501⟩,⟨Z2377,Z6222,Z2377,Z2377⟩,⟨Z3266,Z7340,Z3266,Z3266⟩⟩,⟨⟨Z776,Z4394,Z776,Z776⟩,⟨(R Z1629 u16 16),Z5359,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z6723,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,⟨Z3385,Z7786,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3743,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,Z4620,Z1141,Z1141⟩,⟨(R u37 Z1971 37),(R Z5574 u50 50),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2901,Z6926,Z2901,Z2901⟩⟩,⟨⟨Z472,(R (R Z4004 u8 8) u72 72),Z472,Z472⟩,⟨(R u27 Z1363 27),(R (R Z4798 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2261 108),(R Z5861 u50 50),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3138 121),Z7146,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z679,Z4210,Z679,Z679⟩,⟨Z1517,Z5086,Z1517,Z1517⟩,⟨Z2404,Z6451,Z2404,Z2404⟩,⟨Z3282,Z7383,Z3282,Z3282⟩⟩,⟨⟨(R u18 Z894 18),Z4450,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1654,Z5398,Z1654,Z1654⟩,⟨(R u52 Z2656 52),Z6752,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3446⟩⟩,⟨⟨⟨Z187,Z3799,Z187,Z187⟩,⟨(R Z1195 u85 85),Z4660,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5615,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),Z6991,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z510,(R (R Z4040 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1391 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z5998,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3187,Z7187,Z3187,Z3187⟩⟩,⟨⟨Z707,Z4264,Z707,Z707⟩,⟨Z1542,Z5168,Z1542,Z1542⟩,⟨Z2449,Z6522,Z2449,Z2449⟩,⟨Z3308,Z7659,Z3308,Z3308⟩⟩,⟨⟨(R u91 Z979 91),Z4504,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1815,Z5417,Z1815,Z1815⟩,⟨(R (R (R Z2778 u38 38) u50 50) u53 53),Z6818,(R (R (R Z2778 u38 38) u50 50) u53 53),(R (R (R Z2778 u38 38) u50 50) u53 53)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4550,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1889 101),Z5474,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u55 Z2824 55),Z6860,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1232,Z4710,Z1232,Z1232⟩,⟨Z2150,Z5750,Z2150,Z2150⟩,⟨(R u121 Z2976 121),Z7047,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4098 u50 50),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1430 91),(R (R (R Z4891 u8 8) u50 50) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z6122,Z2341,Z2341⟩,⟨(R u55 Z3219 55),Z7269,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨(R u80 Z752 80),Z4342,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1585 91),(R Z5334 u50 50),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2478 108),Z6672,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3351,Z7718,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3668,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u18 Z1107 18),Z4592,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1934 101),Z5538,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2870 52),Z6905,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3978 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4761 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,(R Z5841 u50 50),Z2222,Z2222⟩,⟨(R Z3075 u44 44),Z7117,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z643 u5 5),Z4150,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1505,Z5014,Z1505,Z1505⟩,⟨Z2381,Z6248,Z2381,Z2381⟩,⟨Z3270,Z7347,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z809 80),Z4406,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1635 80),Z5370,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2597 52),Z6730,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3412,Z7803,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3750,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u85 85),Z4630,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1985 101),Z5583,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R (R Z2908 u116 116) u119 119),Z6971,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R Z481 u2 2),(R (R Z4012 u8 8) u72 72),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1378 91),(R (R (R Z4807 u8 8) u50 50) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),Z5865,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3149 121),Z7158,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z689,Z4226,Z689,Z689⟩,⟨Z1524,Z5091,Z1524,Z1524⟩,⟨Z2418,Z6462,Z2418,Z2418⟩,⟨Z3292,Z7391,Z3292,Z3292⟩⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),Z4462,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),Z5402,(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50)⟩,⟨(R u52 Z2666 52),Z6758,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3465⟩⟩,⟨⟨⟨Z191,Z3814,Z191,Z191⟩,⟨(R Z1199 u119 119),Z4668,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2058,Z5658,Z2058,Z2058⟩,⟨(R u121 Z2940 121),Z7006,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4048 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2294 37),Z6026,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3195,Z7232,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z711 80),Z4278,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1547,Z5188,Z1547,Z1547⟩,⟨(R u108 Z2462 108),Z6532,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3313,Z7666,Z3313,Z3313⟩⟩,⟨⟨Z989,Z4514,Z989,Z989⟩,⟨(R u52 (R u34 Z1821 34) 52),(R Z5425 u50 50),(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨Z2783,Z6824,Z2783,Z2783⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z4560,Z1095,Z1095⟩,⟨(R u101 Z1893 101),(R Z5494 u50 50),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u55 Z2831 55),Z6873,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3868,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1242,Z4718,Z1242,Z1242⟩,⟨Z2162,(R Z5775 u50 50),Z2162,Z2162⟩,⟨(R u121 Z2980 121),Z7056,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4106,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1470,(R (R Z4899 u8 8) u72 72),Z1470,Z1470⟩,⟨(R Z2350 u38 38),Z6140,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3247,Z7282,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z757 80),Z4352,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1592 91),Z5339,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z6706,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨Z3372,Z7726,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,(R Z4600 u50 50),Z1111,Z1111⟩,⟨(R u101 Z1941 101),(R Z5553 u50 50),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2874,Z6911,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3986 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1327 18),(R (R Z4767 u8 8) u72 72),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R u108 Z2253 108),Z5849,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3100 u116 116),Z7123,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z666,(R Z4168 u50 50),Z666,Z666⟩,⟨Z1509,Z5065,Z1509,Z1509⟩,⟨Z2386,Z6262,Z2386,Z2386⟩,⟨Z3274,Z7362,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z819 80),Z4430,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1644 80),(R Z5376 u50 50),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2642 u116 116) u119 119),Z6737,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3432,Z7811,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3757,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u21 Z1151 21),Z4644,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1997 101),Z5591,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2915 57),Z6977,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z498,(R (R Z4022 u8 8) u72 72),Z498,Z498⟩,⟨(R u91 Z1382 91),(R (R Z4816 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2269 108),Z5872,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3172,Z7166,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z699 80),Z4242,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1533,Z5102,Z1533,Z1533⟩,⟨Z2431,Z6489,Z2431,Z2431⟩,⟨Z3298,Z7637,Z3298,Z3298⟩⟩,⟨⟨(R u27 Z945 27),Z4474,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,(R Z5407 u50 50),Z1765,Z1765⟩,⟨(R u52 (R Z2673 u50 50) 52),Z6767,(R u52 (R Z2673 u50 50) 52),(R u52 (R Z2673 u50 50) 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3820,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1206,(R Z4678 u50 50),Z1206,Z1206⟩,⟨(R Z2062 u72 72),Z5685,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2944 121),Z7013,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4064,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z6058,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3199,Z7239,Z3199,Z3199⟩⟩,⟨⟨Z715,(R Z4290 u50 50),Z715,Z715⟩,⟨Z1552,Z5204,Z1552,Z1552⟩,⟨(R u108 Z2466 108),Z6590,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3317,Z7679,Z3317,Z3317⟩⟩,⟨⟨(R u52 (R u18 Z1004 18) 52),Z4526,(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨(R u52 Z1828 52),Z5432,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2793,Z6831,Z2793,Z2793⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1099 21),(R Z4568 u50 50),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1897 101),Z5504,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u55 Z2862 55),Z6884,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨(R Z1250 u72 72),Z4726,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2194 u44 44),Z5780,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7065,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4116,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1495 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2359,Z6188,Z2359,Z2359⟩,⟨(R Z3262 u119 119),Z7334,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z761,Z4362,Z761,Z761⟩,⟨Z1606,Z5348,Z1606,Z1606⟩,⟨Z2537,Z6715,Z2537,Z2537⟩,⟨Z3378,Z7773,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,Z4612,Z1115,Z1115⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5568,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u52 Z2878 52),Z6920,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z459,(R (R Z3994 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1355 u82 82),(R (R (R Z4793 u8 8) u50 50) u72 72),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2257 108),(R Z5854 u50 50),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),Z7139,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨Z1513,Z5079,Z1513,Z1513⟩,⟨Z2395,Z6290,Z2395,Z2395⟩,⟨Z3278,Z7371,Z3278,Z3278⟩⟩,⟨⟨(R u80 Z826 80),Z4442,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1649 80),Z5383,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2652 52),Z6743,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3439,Z7841,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3763,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z4652 u50 50),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R Z2032 u38 38),Z5600,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2932 121),Z6984,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z506,(R (R Z4032 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1387 91),(R (R Z4823 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),Z5963,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3181,Z7179,Z3181,Z3181⟩⟩,⟨⟨Z703,Z4252,Z703,Z703⟩,⟨Z1537,Z5141,Z1537,Z1537⟩,⟨Z2435,Z6502,Z2435,Z2435⟩,⟨Z3302,Z7652,Z3302,Z3302⟩⟩,⟨⟨(R u91 Z970 91),Z4486,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1799,Z5412,Z1799,Z1799⟩,⟨Z2753,Z6773,Z2753,Z2753⟩,Z3521⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3824,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1216,(R Z4688 u50 50),Z1216,Z1216⟩,⟨(R u121 Z2093 121),(R Z5732 u50 50),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),Z7026,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,⟨(R u91 Z1421 91),(R (R Z4864 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z6069,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3204,Z7245,Z3204,Z3204⟩⟩,⟨⟨Z724,Z4300,Z724,Z724⟩,⟨(R u27 Z1560 27),Z5320,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u80 Z2470 80),Z6608,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3323,Z7699,Z3323,Z3323⟩⟩,⟨⟨Z1032,Z4534,Z1032,Z1032⟩,⟨(R u52 Z1837 52),Z5443,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2801,Z6838,Z2801,Z2801⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4544,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5462,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u55 Z2811 55),Z6855,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R Z296 u72 72),Z3858,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1227 u8 8),Z4702,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2140 u44 44),Z5747,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2973 121),Z7042,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4090,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2332,Z6084,Z2332,Z2332⟩,⟨Z3209,Z7264,Z3209,Z3209⟩⟩,⟨⟨(R Z747 u16 16),Z4324,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1572 27),Z5325,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2475,Z6626,Z2475,Z2475⟩,⟨Z3337,Z7707,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1104 21),Z4584,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1903 101),Z5521,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u55 Z2867 55),Z6898,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨(R Z350 u72 72),Z3888,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4741 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2203 108),Z5807,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7112,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4132,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1502,Z4979,Z1502,Z1502⟩,⟨Z2378,Z6224,Z2378,Z2378⟩,⟨Z3267,Z7342,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z804 80),Z4396,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1630 u16 16),Z5361,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6725,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3386,Z7788,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4622,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5577,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨Z2905,Z6927,Z2905,Z2905⟩⟩,⟨⟨Z475,(R (R Z4006 u8 8) u72 72),Z475,Z475⟩,⟨(R u27 Z1365 27),(R (R Z4800 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2262 108),(R Z5862 u50 50),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3142 121),Z7147,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z680,Z4214,Z680,Z680⟩,⟨Z1518,Z5088,Z1518,Z1518⟩,⟨Z2406,Z6452,Z2406,Z2406⟩,⟨Z3283,Z7385,Z3283,Z3283⟩⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),Z4454,(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5399,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2657 52),Z6753,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3447⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3810,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4662,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2048,(R Z5639 u50 50),Z2048,Z2048⟩,⟨(R u121 Z2937 121),Z7001,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z511,(R (R Z4042 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1393 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2287 37),Z6006,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3188,Z7227,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z708 80),Z4266,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1544,Z5171,Z1544,Z1544⟩,⟨(R (R Z2458 u16 16) u44 44),Z6529,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3310,Z7661,Z3310,Z3310⟩⟩,⟨⟨(R u91 Z980 91),Z4506,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1817,Z5419,Z1817,Z1817⟩,⟨(R (R Z2779 u38 38) u50 50),Z6820,(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4554,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u101 Z1890 101),Z5479,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z6862,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨Z317,Z3863,Z317,Z317⟩,⟨Z1234,Z4712,Z1234,Z1234⟩,⟨(R u108 Z2155 108),Z5751,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2977 121),Z7048,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4100 u50 50),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1446,(R (R Z4894 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2342,Z6124,Z2342,Z2342⟩,⟨Z3234,Z7271,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z753 80),Z4344,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1586 91),Z5336,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6680,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3352,Z7720,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨(R u18 Z1108 18),Z4594,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1935 101),(R Z5545 u50 50),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u52 Z2871 52),Z6906,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3980 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4764 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),Z5843,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3090 108),Z7119,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z647,Z4156,Z647,Z647⟩,⟨Z1506,Z5017,Z1506,Z1506⟩,⟨Z2382,Z6250,Z2382,Z2382⟩,⟨Z3271,Z7348,Z3271,Z3271⟩⟩,⟨⟨(R u80 Z813 80),Z4408,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1640 80),Z5372,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u55 (R u52 Z2600 52) 55),Z6731,(R u55 (R u52 Z2600 52) 55),(R u55 (R u52 Z2600 52) 55)⟩,⟨Z3415,Z7805,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,⟨(R (R Z1146 u82 82) u85 85),Z4636,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1986 101),Z5587,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2909 u119 119),Z6973,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z4014 u8 8) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1379 91),(R (R Z4809 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2266 108),Z5869,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3150 121),Z7160,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z690,(R Z4232 u50 50),Z690,Z690⟩,⟨Z1527,(R Z5096 u50 50),Z1527,Z1527⟩,⟨Z2427,Z6464,Z2427,Z2427⟩,⟨Z3294,Z7396,Z3294,Z3294⟩⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u50 50),Z4464,(R (R u18 (R Z909 u2 2) 18) u50 50),(R (R u18 (R Z909 u2 2) 18) u50 50)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R Z5403 u50 50),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨(R u52 Z2667 52),Z6759,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3488⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3816,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4670,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2059 u72 72),Z5662,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2941 121),Z7008,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4052,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R (R (R Z4853 u8 8) u50 50) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2296 37),Z6028,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3196,Z7233,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z712 80),Z4280,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1548,Z5189,Z1548,Z1548⟩,⟨Z2463,Z6570,Z2463,Z2463⟩,⟨Z3314,Z7673,Z3314,Z3314⟩⟩,⟨⟨(R u52 (R u18 Z993 18) 52),Z4516,(R u52 (R u18 Z993 18) 52),(R u52 (R u18 Z993 18) 52)⟩,⟨(R u34 Z1822 34),Z5426,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2788,Z6826,Z2788,Z2788⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4562,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z1894 101),(R Z5496 u50 50),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2859,Z6875,Z2859,Z2859⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3874,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1245,Z4720,Z1245,Z1245⟩,⟨(R Z2168 u98 98),(R Z5776 u50 50),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2981 121),Z7057,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,Z4108,Z605,Z605⟩,⟨Z1476,(R (R Z4900 u8 8) u72 72),Z1476,Z1476⟩,⟨(R Z2351 u38 38),Z6158,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3258 u119 119),Z7284,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u80 Z758 80),Z4354,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1596 91),Z5340,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z6708,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3373,Z7731,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1112 18),Z4602,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1958,Z5561,Z1958,Z1958⟩,⟨Z2875,Z6912,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3988 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,(R (R Z4784 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u108 Z2254 108),Z5851,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3105,Z7125,Z3105,Z3105⟩⟩,⟨⟨Z668,Z4174,Z668,Z668⟩,⟨Z1510,Z5066,Z1510,Z1510⟩,⟨Z2388,Z6264,Z2388,Z2388⟩,⟨Z3275,Z7364,Z3275,Z3275⟩⟩,⟨⟨(R u80 Z822 80),Z4432,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1646 80),Z5377,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2644 u116 116),Z6739,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3433,Z7816,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3758,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4646,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1999 101),Z5593,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),Z6979,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z501,(R (R Z4024 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1383 91),(R (R Z4819 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),Z5954,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3173,Z7171,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z700 80),Z4244,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1534,Z5115,Z1534,Z1534⟩,⟨Z2432,Z6490,Z2432,Z2432⟩,⟨Z3299,Z7638,Z3299,Z3299⟩⟩,⟨⟨(R u27 Z954 27),Z4476,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,Z5408,Z1773,Z1773⟩,⟨(R u101 Z2732 101),Z6768,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3496⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3821,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1208,(R Z4680 u50 50),Z1208,Z1208⟩,⟨(R Z2063 u72 72),Z5700,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2945 121),Z7015,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4068,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),Z6060,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3200,Z7240,Z3200,Z3200⟩⟩,⟨⟨Z716,(R Z4292 u50 50),Z716,Z716⟩,⟨(R u27 Z1554 27),Z5313,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2467 108),Z6592,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3319,Z7681,Z3319,Z3319⟩⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z4528,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u52 (R u34 Z1830 34) 52),Z5434,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨Z2794,Z6833,Z2794,Z2794⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4570,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1898 101),Z5505,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u55 Z2863 55),Z6889,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,⟨(R Z1251 u72 72),Z4728,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2195 u44 44),Z5783,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7067,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4118,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1496,Z4920,Z1496,Z1496⟩,⟨Z2365,Z6202,Z2365,Z2365⟩,⟨(R Z3263 u119 119),Z7335,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z764,Z4366,Z764,Z764⟩,⟨Z1621,Z5350,Z1621,Z1621⟩,⟨(R (R Z2588 u98 98) u116 116),Z6719,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3380,Z7775,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z4614,Z1135,Z1135⟩,⟨(R u37 Z1962 37),Z5571,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2879,Z6921,Z2879,Z2879⟩⟩,⟨⟨Z462,(R (R Z3996 u8 8) u72 72),Z462,Z462⟩,⟨Z1356,(R (R Z4795 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2258 108),(R Z5857 u50 50),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3132 121),Z7140,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z676,Z4190,Z676,Z676⟩,⟨Z1514,Z5081,Z1514,Z1514⟩,⟨Z2398,Z6292,Z2398,Z2398⟩,⟨Z3279,Z7372,Z3279,Z3279⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4444,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1650,Z5388,Z1650,Z1650⟩,⟨(R u52 Z2653 52),Z6745,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3441,Z7847,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z175,Z3764,Z175,Z175⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4654,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5602 u50 50),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),Z6986,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z507,(R (R Z4034 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1388 91),(R (R Z4825 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),Z5982,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3182,Z7180,Z3182,Z3182⟩⟩,⟨⟨Z704,Z4254,Z704,Z704⟩,⟨Z1539,Z5144,Z1539,Z1539⟩,⟨Z2437,Z6504,Z2437,Z2437⟩,⟨Z3303,Z7654,Z3303,Z3303⟩⟩,⟨⟨(R u91 Z971 91),(R Z4492 u50 50),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1812,Z5413,Z1812,Z1812⟩,⟨(R (R (R Z2774 u38 38) u50 50) u53 53),Z6774,(R (R (R Z2774 u38 38) u50 50) u53 53),(R (R (R Z2774 u38 38) u50 50) u53 53)⟩,Z3522⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3825,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1222 u8 8),(R Z4690 u50 50),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2106 121),Z5734,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),Z7028,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4078,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),(R (R Z4872 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z6070,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3205,Z7247,Z3205,Z3205⟩⟩,⟨⟨Z735,Z4306,Z735,Z735⟩,⟨(R u27 Z1565 27),(R Z5321 u50 50),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u80 Z2471 80),Z6610,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3325,Z7700,Z3325,Z3325⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4536,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u108 Z1849 108),Z5452,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2802,Z6848,Z2802,Z2802⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1044 21),Z4546,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1879 37),Z5463,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u55 Z2813 55),Z6857,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R Z297 u72 72),Z3859,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1228,Z4704,Z1228,Z1228⟩,⟨(R u108 Z2144 108),Z5748,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),Z7044,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4094,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1428 91),(R (R (R Z4889 u8 8) u50 50) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2335,Z6090,Z2335,Z2335⟩,⟨Z3210,Z7266,Z3210,Z3210⟩⟩,⟨⟨(R Z749 u16 16),Z4326,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1580 91),Z5326,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u80 Z2476 80),Z6628,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3339,Z7709,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1105 21),Z4586,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1904 101),Z5535,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u55 Z2868 55),Z6900,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z352,(R (R Z3974 u8 8) u72 72),Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4753 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),(R Z5839 u50 50),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7113,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4140,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1503,Z5000,Z1503,Z1503⟩,⟨Z2379,Z6230,Z2379,Z2379⟩,⟨Z3268,Z7344,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z806 80),(R Z4398 u50 50),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1631 u16 16),Z5366,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6726,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3388,Z7790,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4626 u50 50),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1973 37),Z5578,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2906 u116 116) u119 119),Z6929,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z478,(R (R Z4008 u8 8) u72 72),Z478,Z478⟩,⟨(R u27 Z1372 27),(R (R Z4801 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2263 108),Z5863,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3143 121),Z7149,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z681,Z4218,Z681,Z681⟩,⟨Z1519,Z5089,Z1519,Z1519⟩,⟨Z2407,Z6458,Z2407,Z2407⟩,⟨Z3284,Z7387,Z3284,Z3284⟩⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),Z4456,(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5400,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2664 52),Z6755,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3449⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3811,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4664,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2049,(R Z5642 u50 50),Z2049,Z2049⟩,⟨(R u121 Z2938 121),Z7003,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4044 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1394,(R (R Z4836 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u37 Z2290 37),Z6010,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3192,Z7229,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z709 80),Z4268,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1545,Z5174,Z1545,Z1545⟩,⟨(R (R Z2460 u16 16) u44 44),Z6530,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3311,Z7662,Z3311,Z3311⟩⟩,⟨⟨(R u91 Z982 91),Z4510,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1818,Z5421,Z1818,Z1818⟩,⟨Z2780,Z6821,Z2780,Z2780⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4556,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1891 101),Z5492,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z6869,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨Z320,Z3864,Z320,Z320⟩,⟨Z1236,Z4714,Z1236,Z1236⟩,⟨(R u108 Z2156 108),Z5752,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2978 121),Z7050,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4102,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1447,(R (R Z4895 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2345,Z6134,Z2345,Z2345⟩,⟨Z3240,Z7278,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z754 80),(R Z4346 u50 50),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1590 91),Z5337,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6686,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3353,Z7722,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,Z4596,Z1109,Z1109⟩,⟨(R u101 Z1939 101),Z5546,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2872 52),Z6908,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3982 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z4765 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2251 108),Z5847,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3094 108),Z7120,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,⟨Z1507,Z5019,Z1507,Z1507⟩,⟨Z2383,Z6252,Z2383,Z2383⟩,⟨Z3272,Z7350,Z3272,Z3272⟩⟩,⟨⟨(R u80 Z815 80),Z4414,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1641,Z5373,Z1641,Z1641⟩,⟨Z2636,Z6732,Z2636,Z2636⟩,⟨Z3417,Z7807,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z149,Z3754,Z149,Z149⟩,⟨(R Z1147 u82 82),Z4640,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1988 101),Z5588,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R (R Z2910 u116 116) u119 119),Z6974,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z492,(R (R Z4016 u8 8) u72 72),Z492,Z492⟩,⟨(R u91 Z1380 91),(R (R Z4812 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2267 108),Z5870,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3155,Z7162,Z3155,Z3155⟩⟩,⟨⟨Z691,Z4234,Z691,Z691⟩,⟨Z1528,Z5098,Z1528,Z1528⟩,⟨Z2429,Z6472,Z2429,Z2429⟩,⟨Z3295,Z7634,Z3295,Z3295⟩⟩,⟨⟨Z936,Z4466,Z936,Z936⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R Z5404 u50 50),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50)⟩,⟨(R u52 (R Z2670 u50 50) 52),Z6761,(R u52 (R Z2670 u50 50) 52),(R u52 (R Z2670 u50 50) 52)⟩,Z3489⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3817,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1201,Z4672,Z1201,Z1201⟩,⟨(R Z2060 u72 72),Z5668,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2942 121),Z7010,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4056,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),(R (R Z4855 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),Z6030,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3197,Z7235,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z713 80),Z4286,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1549,Z5191,Z1549,Z1549⟩,⟨Z2464,Z6572,Z2464,Z2464⟩,⟨Z3315,Z7675,Z3315,Z3315⟩⟩,⟨⟨(R u18 Z1001 18),Z4518,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u52 Z1824 52),Z5428,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2790,Z6828,Z2790,Z2790⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1097 21),Z4564,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1895 101),(R Z5498 u50 50),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u55 (R u52 Z2860 52) 55),Z6877,(R u55 (R u52 Z2860 52) 55),(R u55 (R u52 Z2860 52) 55)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3875,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),Z4722,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2170,(R Z5778 u50 50),Z2170,Z2170⟩,⟨(R u121 Z2982 121),Z7060,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4112,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1483,(R (R Z4901 u8 8) u72 72),Z1483,Z1483⟩,⟨(R Z2353 u38 38),Z6166,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3259 u119 119),Z7286,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u80 Z759 80),Z4358,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1597 91),Z5341,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),Z6713,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z1113 18),Z4608,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1959 37),(R Z5566 u50 50),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u52 Z2876 52),Z6914,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3990 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,(R (R Z4785 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2255 108),Z5852,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3106 57),Z7127,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z669,Z4178,Z669,Z669⟩,⟨Z1511,Z5072,Z1511,Z1511⟩,⟨Z2389,Z6270,Z2389,Z2389⟩,⟨Z3276,Z7367,Z3276,Z3276⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4436,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1647,Z5378,Z1647,Z1647⟩,⟨(R (R Z2645 u116 116) u119 119),Z6740,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3434,Z7834,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3760,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u55 Z1158 55),Z4648,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨Z2011,Z5597,Z2011,Z2011⟩,⟨(R u121 Z2930 121),Z6981,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z503,(R (R (R Z4026 u8 8) u50 50) u72 72),Z503,Z503⟩,⟨(R u91 Z1384 91),(R (R Z4821 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),Z5956,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3174,Z7176,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z701 80),Z4246,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1535,Z5116,Z1535,Z1535⟩,⟨Z2433,Z6491,Z2433,Z2433⟩,⟨Z3300,Z7640,Z3300,Z3300⟩⟩,⟨⟨(R u91 Z964 91),Z4478,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1787 u33 33),Z5409,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u101 Z2734 101),Z6770,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3517⟩⟩,⟨⟨⟨Z247,Z3822,Z247,Z247⟩,⟨Z1210,(R Z4684 u50 50),Z1210,Z1210⟩,⟨Z2064,Z5704,Z2064,Z2064⟩,⟨Z2946,Z7022,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z558 91),Z4070,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),(R (R Z4861 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),Z6066,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3201,Z7242,Z3201,Z3201⟩⟩,⟨⟨Z717,Z4296,Z717,Z717⟩,⟨(R u27 Z1558 27),Z5316,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6598,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3321,Z7686,Z3321,Z3321⟩⟩,⟨⟨(R u52 Z1008 52),(R Z4530 u50 50),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u34 Z1831 34),Z5436,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2797,Z6834,Z2797,Z2797⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4576,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1899 101),Z5506,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u55 (R u52 Z2864 52) 55),Z6892,(R u55 (R u52 Z2864 52) 55),(R u55 (R u52 Z2864 52) 55)⟩⟩,⟨⟨(R Z347 u72 72),Z3883,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1252 u72 72),Z4730,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2197 108),Z5784,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7107,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z619,Z4120,Z619,Z619⟩,⟨(R Z1499 u85 85),Z4955,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2374,Z6209,Z2374,Z2374⟩,⟨Z3264,Z7337,Z3264,Z3264⟩⟩,⟨⟨Z765,Z4368,Z765,Z765⟩,⟨(R Z1627 u16 16),Z5352,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2589 u82 82) u116 116),Z6720,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3382,Z7782,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,Z4616,Z1136,Z1136⟩,⟨(R u37 Z1969 37),(R Z5572 u50 50),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2899,Z6923,Z2899,Z2899⟩⟩,⟨⟨Z469,(R (R Z4000 u8 8) u72 72),Z469,Z469⟩,⟨(R Z1357 u82 82),(R (R Z4796 u8 8) u72 72),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2259 108),(R Z5859 u50 50),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),Z7142,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z677,Z4202,Z677,Z677⟩,⟨Z1515,(R Z5082 u50 50),Z1515,Z1515⟩,⟨Z2401,Z6449,Z2401,Z2401⟩,⟨Z3280,Z7374,Z3280,Z3280⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4446 u50 50),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1651 80),Z5393,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2654 52),Z6747,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3443⟩⟩,⟨⟨⟨Z177,Z3773,Z177,Z177⟩,⟨Z1180,Z4656,Z1180,Z1180⟩,⟨(R (R Z2034 u8 8) u38 38),Z5610,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z6987,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z508,(R (R Z4036 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1389 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z5986,Z2276,Z2276⟩,⟨Z3184,Z7182,Z3184,Z3184⟩⟩,⟨⟨Z705,Z4256,Z705,Z705⟩,⟨Z1540,Z5156,Z1540,Z1540⟩,⟨Z2438,Z6513,Z2438,Z2438⟩,⟨Z3304,Z7655,Z3304,Z3304⟩⟩,⟨⟨(R u91 Z973 91),Z4498,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1813,Z5414,Z1813,Z1813⟩,⟨(R (R (R Z2776 u38 38) u50 50) u53 53),Z6776,(R (R (R Z2776 u38 38) u50 50) u53 53),(R (R (R Z2776 u38 38) u50 50) u53 53)⟩,Z3524⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3835,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1223,(R Z4692 u50 50),Z1223,Z1223⟩,⟨Z2112,Z5735,Z2112,Z2112⟩,⟨(R u57 Z2952 57),Z7030,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4080,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6071,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3206,Z7257,Z3206,Z3206⟩⟩,⟨⟨Z738,Z4308,Z738,Z738⟩,⟨(R u27 Z1566 27),Z5322,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2472 108),Z6612,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3326,Z7702,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4538,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1851,Z5457,Z1851,Z1851⟩,⟨Z2803,Z6850,Z2803,Z2803⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33964 ok33964)
