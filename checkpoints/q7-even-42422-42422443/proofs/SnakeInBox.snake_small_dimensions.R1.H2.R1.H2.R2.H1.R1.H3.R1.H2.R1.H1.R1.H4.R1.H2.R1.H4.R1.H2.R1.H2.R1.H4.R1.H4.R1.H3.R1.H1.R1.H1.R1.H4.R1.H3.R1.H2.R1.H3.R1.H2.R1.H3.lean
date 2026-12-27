import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s25817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288799225069596) (lf 57349) (lf 57349)) (node (lf 10920724719606218129416) (lf 9372026955618059157562) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1035945575865442498) (lf 6051225687487578062860) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8389599349)) (node (node (lf 92919001391241) (lf 1117009268907638868) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468655) (lf 846775145363636232) (lf 16040468655) (lf 16040468655)) (node (lf 14967038103) (lf 8707754993589701623822) (lf 14967038103) (lf 14967038103)) (lf 1148555360443678910)) (node (node (lf 84023517438318590189256710) (lf 864774697781821464) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564839) (lf 792723697793630244) (lf 1564839) (lf 1564839)) (node (lf 8634112179769926238370) (lf 8781650074967428808752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359011)) (node (node (lf 4362330137) (lf 9150611973642008690728) (lf 4362330137) (lf 4362330137)) (node (lf 139100906021037) (lf 1112519965682810988) (lf 139100906021037) (lf 139100906021037)) (lf 13429788193594314408036) (lf 3342691))) (node (node (node (lf 1597587) (lf 1026927928699289640) (lf 1597587) (lf 1597587)) (node (lf 128654538801314) (lf 8855464081656258527296) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925339) (lf 8191147079233580695564) (lf 1925339) (lf 1925339)) (lf 16443547861)) (node (node (lf 95118293082253) (lf 1080990367493259366) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 806234502648332300) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376087579) (lf 8781442897289941483546) (lf 6376087579) (lf 6376087579)) (lf 8389599297)) (node (node (lf 50029859659795) (lf 864776895194464284) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526453) (lf 846773490995847216) (lf 12953526453) (lf 12953526453)) (node (lf 16443547813) (lf 8781650085962545086532) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 11208532131) (lf 8486367059599694495788) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 8190993954647226564616) (lf 4228341791) (lf 4228341791)) (lf 69826572574823) (lf 3162479))) (node (node (node (lf 13221568645) (lf 107214061436974) (lf 13221568645) (lf 13221568645)) (node (lf 12685025453) (lf 1144040757645852744) (lf 12685025453) (lf 12685025453)) (node (lf 16040845519) (lf 8781650055176219508748) (lf 16040845519) (lf 16040845519)) (lf 8389615707)) (node (node (lf 927837191354310790) (lf 1026919680751468596) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8855301943827497320592) (lf 693632411363393550) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16913219796) (lf 7305703376888051138596) (lf 16913219796) (lf 16913219796)) (lf 3211529)) (node (node (lf 1946378253) (lf 7822284265248361283614) (lf 1946378253) (lf 1946378253)) (node (lf 16845873339) (lf 891816085010481203) (lf 16845873339) (lf 16845873339)) (lf 16712081639) (lf 3522875)) (node (node (lf 88255274414894044026257412) (lf 8486367060699206123566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575921) (lf 8707601867903835865096) (lf 4362575921) (lf 4362575921)) (lf 9372022478413690945710) (lf 3473785))) (node (node (node (lf 13355835527) (lf 107215269199936) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 135805658841139) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852433477) (lf 6936768483318561112078) (lf 7852433477) (lf 7852433477)) (lf 8389500989)) (node (node (lf 10403111059) (lf 139647641436256) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 999877190588547086) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 140202699612319) (lf 8707863092075386617892) (lf 140202699612319) (lf 140202699612319)) (lf 3326223)) (node (node (lf 6375596055) (lf 9150368779262130241576) (lf 6375596055) (lf 6375596055)) (node (lf 35738221912093) (lf 1112518863486812228) (lf 35738221912093) (lf 35738221912093)) (lf 8255283307) (lf 3457353)) (node (node (lf 11745435815) (lf 8412580087702768582708) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 8781532959386884407304) (lf 1728707) (lf 1728707)) (lf 111830139851395718072385586) (lf 13087408224)))) (node (node (node (node (lf 286727) (lf 107212853477404) (lf 286727) (lf 286727)) (node (lf 101716168319113) (lf 1080969471201968192) (lf 101716168319113) (lf 101716168319113)) (node (lf 180324806475784) (lf 8707556834106585333772) (lf 180324806475784) (lf 180324806475784)) (lf 8389566565)) (node (node (lf 756688309946753158) (lf 1135024766928781398) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16040583343) (lf 891787500996575240) (lf 16040583343) (lf 16040583343)) (node (lf 16711868629) (lf 8781713106670514438158) (lf 16711868629) (lf 16711868629)) (lf 8523849849)) (node (node (lf 14429659287) (lf 7084261378811794538524) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 846775147242684452) (lf 2023591) (lf 2023591)) (node (lf 59930162274341) (lf 8707746011679214305340) (lf 59930162274341) (lf 59930162274341)) (lf 3227941)) (node (node (lf 6509797401) (lf 6862999537914772619308) (lf 6509797401) (lf 6509797401)) (node (lf 139101174472885) (lf 6493884492663606050824) (lf 139101174472885) (lf 139101174472885)) (lf 13429788193594314358828) (lf 3539301))) (node (node (node (lf 872488965) (lf 878300894926897196) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 9371981922920320254016) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 7305757406889440149516) (lf 7449731143) (lf 7449731143)) (lf 1040503)) (node (node (lf 94568470126724) (lf 1144046259834699888) (lf 94568470126724) (lf 94568470126724)) (node (lf 132504104607919) (lf 1112485874379390988) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794259) (lf 7305793443383040573466) (lf 1794259) (lf 1794259)) (lf 8121098337)) (node (node (lf 85232590957988797898440714) (lf 8855301932278463594524) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 891809487940640816) (lf 12953526441) (lf 12953526441)) (node (lf 9003074083391570215076) (lf 8781713137456840015942) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375413)) (node (node (lf 1859747) (lf 1135001672419442732) (lf 1859747) (lf 1859747)) (node (lf 12953575599) (lf 6493947543058389352456) (lf 12953575599) (lf 12953575599)) (lf 110620845065368920025317422) (lf 3342703))) (node (node (node (lf 882795696314450053) (lf 878304193998700596) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11611185293) (lf 1144052852273938504) (lf 11611185293) (lf 11611185293)) (node (lf 1966286) (lf 6936669404126758780942) (lf 1966286) (lf 1966286)) (lf 17114833147)) (node (node (lf 97316511015049) (lf 1026922979286351930) (lf 97316511015049) (lf 97316511015049)) (node (lf 417827) (lf 1112479277443743758) (lf 417827) (lf 417827)) (node (lf 16913170588) (lf 7231970443788607258660) (lf 16913170588) (lf 16913170588)) (lf 3326217)) (node (node (lf 4093878285) (lf 8855301933377975222302) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 1112518862949941308) (lf 1548349) (lf 1548349)) (lf 16175112361) (lf 3326269)) (node (node (lf 125905692598437) (lf 1080959575597318190) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194305118384) (lf 7305703361494888349704) (lf 869299194305118384) (lf 869299194305118384)) (lf 7584210993) (lf 3539325))) (node (node (node (lf 1122313) (lf 1035935129564659776) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 693629112828510216) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 8707655914397899292686) (lf 14295916741) (lf 14295916741)) (lf 16980598973)) (node (node (lf 5704687635) (lf 5829873772398985314328) (lf 5704687635) (lf 5704687635)) (node (lf 1098981675319574692) (lf 1071934784626606094) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1144036915530088606) (lf 7305757426680649449520) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3277077)) (node (node (lf 52228882915343) (lf 7084360464600666636328) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919687724) (lf 1062958370958917683) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 16846266603) (lf 3342667)) (node (node (lf 15503581351) (lf 1144013269854912564) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 8707863076682223829000) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2007251) (lf 136352529252472)))) (node (node (node (node (lf 1106053) (lf 1144021518205829148) (lf 1106053) (lf 1106053)) (node (lf 11879653513) (lf 8855392024062220468288) (lf 11879653513) (lf 11879653513)) (node (lf 876611) (lf 7231862344203410636812) (lf 876611) (lf 876611)) (lf 7852433461)) (node (node (lf 221195) (lf 131954482479200) (lf 221195) (lf 221195)) (node (lf 26941189365801) (lf 1112518859460280328) (lf 26941189365801) (lf 26941189365801)) (node (lf 16644751572) (lf 7305649328194964455450) (lf 16644751572) (lf 16644751572)) (lf 8523817073)) (node (node (lf 1253401) (lf 6862963500321660567580) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 891811143516471332) (lf 3825639465) (lf 3825639465)) (node (lf 15369789637) (lf 8781541995173441486908) (lf 15369789637) (lf 15369789637)) (lf 3375401)) (node (node (lf 1297089471254331416) (lf 9150395803058917769260) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 103915996946589) (lf 8190984947447971807240) (lf 103915996946589) (lf 103915996946589)) (lf 132507057823917) (lf 3457383))) (node (node (node (lf 106501) (lf 107213927219244) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 9298276011418640646208) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731087) (lf 7305793435686459179020) (lf 7449731087) (lf 7449731087)) (lf 2089207)) (node (node (lf 9961593105863866925062) (lf 864777999537930270) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751766673) (lf 891811141905858572) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846151899) (lf 8191246166121964421146) (lf 16846151899) (lf 16846151899)) (lf 14167666970339222224960)) (node (node (lf 981871590655615122) (lf 1144000075715575836) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622825) (lf 999897535378866224) (lf 16711622825) (lf 16711622825)) (lf 13208400238163494748198) (lf 3359031)) (node (node (lf 29140078370853) (lf 7084360467899201519662) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 8191047997842755108872) (lf 12819325087) (lf 12819325087)) (lf 140203907735787) (lf 3473779))) (node (node (node (lf 1543626759) (lf 1080971125033140276) (lf 1543626759) (lf 1543626759)) (node (lf 15906218125) (lf 1135043453861691488) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 8781343811501069385742) (lf 1728595) (lf 1728595)) (lf 17114816747)) (node (node (lf 9731940489) (lf 105562780729408) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 846754799298174990) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 8781496945983028166692) (lf 53332690001951) (lf 53332690001951)) (lf 3260685)) (node (node (lf 12684861595) (lf 1144001175227007006) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311931) (lf 891820490371940420) (lf 68723839311931) (lf 68723839311931)) (lf 1117024664420122792) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 9298194936729743179822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624272048) (lf 7231970428395444469768) (lf 106115624272048) (lf 106115624272048)) (lf 16175194289) (lf 107212585435160))) (node (node (node (lf 9740205143286557491204) (lf 1144021520621748288) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 806234502379896840) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416773) (lf 8191201123528620867598) (lf 16443416773) (lf 16443416773)) (lf 16980484285)) (node (node (lf 10182836931263069306884) (lf 711652310450946072) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515699) (lf 792718200235491354) (lf 1515699) (lf 1515699)) (node (lf 794719) (lf 7305793455477668479024) (lf 794719) (lf 794719)) (lf 3195163)) (node (node (lf 855771350710796430) (lf 864783493874843688) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 95509714830349899516968988) (lf 1071965574978715718) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1958123) (lf 3490139)) (node (node (lf 26940786663433) (lf 9372026952319524274228) (lf 26940786663433) (lf 26940786663433)) (node (lf 125358554259650) (lf 6051171644292049518604) (lf 125358554259650) (lf 125358554259650)) (lf 2056419) (lf 774702703288090648)))) (node (node (node (node (lf 1204359) (lf 878307491728326696) (lf 1204359) (lf 1204359)) (node (lf 15772016803) (lf 1080969471202164800) (lf 15772016803) (lf 15772016803)) (node (lf 1794255) (lf 8781388846397831544844) (lf 1794255) (lf 1794255)) (lf 16712114357)) (node (node (lf 1206988891270258698) (lf 1080989267981631588) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11216124826914795126824) (lf 806222408020246540) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16644735128) (lf 7231916395095520575514) (lf 16644735128) (lf 16644735128)) (lf 8523751489)) (node (node (lf 10268893321) (lf 9371720694350722990108) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 1062947929356861476) (lf 8120705081) (lf 8120705081)) (node (lf 16443613413) (lf 8191246189211708604484) (lf 16443613413) (lf 16443613413)) (lf 3440943)) (node (node (lf 1335331) (lf 864785691287486508) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 6051171642093026263048) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1135039063399415980) (lf 3244397))) (node (node (node (lf 565253) (lf 1135014320024813612) (lf 565253) (lf 565253)) (node (lf 59927477723173) (lf 1144031961552699464) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695887) (lf 8191246158425383026700) (lf 1695887) (lf 1695887)) (lf 1693419988264583224)) (node (node (lf 96217938927759) (lf 1144006673993547816) (lf 96217938927759) (lf 96217938927759)) (node (lf 132504104607913) (lf 1112518859728715788) (lf 132504104607913) (lf 132504104607913)) (node (lf 16980336853) (lf 8781650062872800903194) (lf 16980336853) (lf 16980336853)) (lf 3252619)) (node (node (lf 1286173) (lf 7084324430306089467934) (lf 1286173) (lf 1286173)) (node (lf 11585104751533025091634) (lf 1112518862144634928) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 9076870067985174806694) (lf 3522871)) (node (node (lf 88253503491431971867082756) (lf 9150422825756193669166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 6936714436824497684488) (lf 17114325151) (lf 17114325151)) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 9597689991) (lf 878307492936286266) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 9372081028500401651824) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 7305649321597894688782) (lf 14430134419) (lf 14430134419)) (lf 9372081034554964132026)) (node (node (lf 1204243) (lf 9664462920) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1112496869630050318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105785658228184424664121374) (lf 8781532974780047196196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211535)) (node (node (lf 2080595991) (lf 7084324435803647606824) (lf 2080595991) (lf 2080595991)) (node (lf 33539064438813) (lf 999906877402497092) (lf 33539064438813) (lf 33539064438813)) (lf 136355549839528) (lf 3342661)) (node (node (lf 3154452519) (lf 9150422829054728552500) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 8781496930589865377800) (lf 581699) (lf 581699)) (lf 16175177905) (lf 107214464483380))) (node (node (node (lf 84122371432583) (lf 138551552344136) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594819598) (lf 806241099449761800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967038163) (lf 8191237152325639897102) (lf 14967038163) (lf 14967038163)) (lf 8523735135)) (node (node (lf 10182981059645553180676) (lf 774702703623634968) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 2023609) (lf 891811142845382682) (lf 2023609) (lf 2023609)) (node (lf 15504023779) (lf 8191246178216592326704) (lf 15504023779) (lf 15504023779)) (lf 3326235)) (node (node (lf 999903581552427150) (lf 92365419773992) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139101174472891) (lf 1071978765091717214) (lf 139101174472891) (lf 139101174472891)) (lf 68727060930661) (lf 3293535)) (node (node (lf 10920724719606218145828) (lf 9371810782835944980538) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 56630687899719) (lf 7305550241306580729868) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 107212585041944))))) (node (node (node (node (node (lf 155653) (lf 878300893853155356) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 954868679756546112) (lf 11342766245) (lf 11342766245)) (node (lf 963883583311200390) (lf 6493947545257412608012) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121131109)) (node (node (lf 684626317392527492) (lf 1135023667417153620) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419407) (lf 882803942382665736) (lf 11745419407) (lf 11745419407)) (node (lf 14430036119) (lf 8781541969884674048014) (lf 14430036119) (lf 14430036119)) (lf 1148555360443547838)) (node (node (lf 10268893331) (lf 9298023787849274884120) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 806241101328810020) (lf 1564823) (lf 1564823)) (node (lf 1876069) (lf 8781713125362212110384) (lf 1876069) (lf 1876069)) (lf 3457315)) (node (node (lf 6509813785) (lf 9371972902526925963304) (lf 6509813785) (lf 6509813785)) (node (lf 139100906021021) (lf 5239505895649074839560) (lf 139100906021021) (lf 139100906021021)) (lf 13429734148749317144620) (lf 3375461))) (node (node (node (lf 1597603) (lf 1080971124227833896) (lf 1597603) (lf 1597603)) (node (lf 128655344124076) (lf 9298185939426093072448) (lf 128655344124076) (lf 128655344124076)) (node (lf 128657491869890) (lf 8707655913298387664908) (lf 128657491869890) (lf 128657491869890)) (lf 16443547829)) (node (node (lf 85771571798148) (lf 1135033563021803622) (lf 85771571798148) (lf 85771571798148)) (node (lf 132503030849709) (lf 792710503654096908) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586587) (lf 8191201130125690634266) (lf 6107586587) (lf 6107586587)) (lf 8389533793)) (node (node (lf 85231410240267290920763402) (lf 7822284264148849655836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 846775148047990832) (lf 12416622761) (lf 12416622761)) (node (lf 15369543845) (lf 8781713136357328388164) (lf 15369543845) (lf 15369543845)) (lf 3260721)) (node (node (lf 1351843) (lf 8855301941074556616748) (lf 1351843) (lf 1351843)) (node (lf 8523341883) (lf 8707502788712033533960) (lf 8523341883) (lf 8523341883)) (lf 62129856897071) (lf 3211631))) (node (node (node (lf 11074117765) (lf 1026927929101942830) (lf 11074117765) (lf 11074117765)) (node (lf 11879686285) (lf 1135039055815114824) (lf 11879686285) (lf 11879686285)) (node (lf 14966972559) (lf 8781713105571002810380) (lf 14966972559) (lf 14966972559)) (lf 8389615675)) (node (node (lf 79724190736521) (lf 1135006071808557108) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 806229005224329230) (lf 1466419) (lf 1466419)) (node (lf 14631469212) (lf 8191147092427720228900) (lf 14631469212) (lf 14631469212)) (lf 3227913)) (node (node (lf 4093878299) (lf 7896071241543333707806) (lf 4093878299) (lf 4093878299)) (node (lf 12819325083) (lf 999902483382517820) (lf 12819325083) (lf 12819325083)) (lf 16175128745) (lf 3195197)) (node (node (lf 88255274414894044227608580) (lf 9298023799943902789678) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575921) (lf 8781388844198808289288) (lf 4362575921) (lf 4362575921)) (lf 1974385) (lf 3187075))) (node (node (node (lf 13355901063) (lf 954870336271843392) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 806221308240166920) (lf 130304812884109) (lf 130304812884109)) (node (lf 1531287650685304900) (lf 7231916388498450808846) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 14020088513050675347516)) (node (node (lf 14161207443) (lf 1035953268285292644) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1062947927880466446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699579551) (lf 8781650068370359042084) (lf 140202699579551) (lf 140202699579551)) (lf 3178773)) (node (node (lf 4228112399) (lf 9297942731852075089960) (lf 4228112399) (lf 4228112399)) (node (lf 33538661785629) (lf 1071964470836232243) (lf 33538661785629) (lf 33538661785629)) (lf 8255299691) (lf 3162443)) (node (node (lf 15503532199) (lf 9150449850652492824628) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 8191246156226359771144) (lf 1859779) (lf 1859779)) (lf 2023669) (lf 125357412974692)))) (node (node (node (node (lf 286739) (lf 1080971123422527516) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 1116998268757803072) (lf 12416524453) (lf 12416524453)) (node (lf 647235) (lf 8781343810401557757964) (lf 647235) (lf 647235)) (lf 8389566517)) (node (node (lf 756688309946753156) (lf 1144031966183538774) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16040452239) (lf 999897532694511624) (lf 16040452239) (lf 16040452239)) (node (lf 14430150809) (lf 6493992588950267789338) (lf 14430150809) (lf 14430150809)) (lf 8523849841)) (node (node (lf 10671546515) (lf 711654509474201628) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 882803944261713956) (lf 2023575) (lf 2023575)) (node (lf 13134604257418382426148) (lf 8781532987974186729532) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260709)) (node (node (lf 6510092317) (lf 7084360466799689891884) (lf 6510092317) (lf 6510092317)) (node (lf 106115557073053) (lf 6936606350433440595976) (lf 106115557073053) (lf 106115557073053)) (lf 139104396091627) (lf 3359079))) (node (node (node (lf 73733) (lf 878304193461829676) (lf 73733) (lf 73733)) (node (lf 33538393350181) (lf 9150666030031676768320) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302181903) (lf 8191201122429109239820) (lf 5302181903) (lf 5302181903)) (lf 974951)) (node (node (lf 1171471) (lf 1135043458626453624) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 846775145632071692) (lf 106114751766697) (lf 106114751766697)) (node (lf 2056411) (lf 8191237158922709663770) (lf 2056411) (lf 2056411)) (lf 8121098305)) (node (node (lf 102815008792731) (lf 1080949679992668188) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 891811144321777712) (lf 12953526425) (lf 12953526425)) (node (lf 1892455) (lf 8781713150650979549278) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 1351717) (lf 1144008871808401452) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 6936669400828223897608) (lf 12953575583) (lf 12953575583)) (lf 110621361578709332567638062) (lf 3482023))) (node (node (node (lf 1105927) (lf 878307492533633076) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 1117024657037197408) (lf 15906218149) (lf 15906218149)) (node (lf 1687696) (lf 7231817309306648477710) (lf 1687696) (lf 1687696)) (lf 16980599019)) (node (node (lf 9731956873) (lf 1135009370343440442) (lf 9731956873) (lf 9731956873)) (node (lf 417811) (lf 792711603165724686) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 7305757420083579682852) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 4093878285) (lf 9150449838557864919070) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 1071960072789655603) (lf 35738222026805) (lf 35738222026805)) (lf 16711983273) (lf 3350935)) (node (node (lf 125906229502117) (lf 1144009971320029230) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 8191147077034557440008) (lf 869299194305118384) (lf 869299194305118384)) (lf 7584194609) (lf 3383707))) (node (node (node (lf 40134925950983) (lf 1080971125838446656) (lf 40134925950983) (lf 40134925950983)) (node (lf 61026184060967) (lf 806229004821676040) (lf 61026184060967) (lf 61026184060967)) (node (lf 1745093) (lf 8781442890692871716878) (lf 1745093) (lf 1745093)) (lf 16980549869)) (node (node (lf 3557007385) (lf 7084252369413516525592) (lf 3557007385) (lf 3557007385)) (node (lf 466983) (lf 1112519959374577678) (lf 466983) (lf 466983)) (node (lf 1144036915530023070) (lf 8191201142220318539824) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293461)) (node (node (lf 122606218076303) (lf 9297969753449839362088) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919687708) (lf 1062958375723958342) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1941739) (lf 3391829)) (node (node (lf 15503515783) (lf 1135006070466150452) (lf 15503515783) (lf 15503515783)) (node (lf 11953940559313576148996) (lf 8781650052977196253192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007219) (lf 138551552508028)))) (node (node (node (node (lf 1204357) (lf 963877533244899358) (lf 1204357) (lf 1204357)) (node (lf 12416524425) (lf 9371900858127027437632) (lf 12416524425) (lf 12416524425)) (node (lf 876635) (lf 7305649320498383061004) (lf 876635) (lf 876635)) (lf 16980582645)) (node (node (lf 1155085) (lf 136352529055840) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 1071931485487259656) (lf 35737416622121) (lf 35737416622121)) (node (lf 14363033752) (lf 8707601877799440515098) (lf 14363033752) (lf 14363033752)) (lf 8523817057)) (node (node (lf 204823) (lf 7084324429206577840156) (lf 204823) (lf 204823)) (node (lf 3825639449) (lf 999889283538378788) (lf 3825639449) (lf 3825639449)) (node (lf 15369789605) (lf 8707863105269526151228) (lf 15369789605) (lf 15369789605)) (lf 3457321)) (node (node (lf 1297089473536049180) (lf 7084387488397454164012) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 139100905971885) (lf 8707493781512778776584) (lf 139100905971885) (lf 139100905971885)) (lf 139104127590573) (lf 3539303))) (node (node (node (lf 2483134469) (lf 1026927928967725100) (lf 2483134469) (lf 2483134469)) (node (lf 59927477755949) (lf 9372062987713613070400) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695943) (lf 8191237151226128269324) (lf 1695943) (lf 1695943)) (lf 2023655)) (node (node (lf 9961593105864873598986) (lf 86871082860574) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132504104607917) (lf 999897532962947084) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070875) (lf 8707755000186771390490) (lf 14967070875) (lf 14967070875)) (lf 14167666968140198969408)) (node (node (lf 981886983952629915) (lf 9372026939125384740892) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 999895882286219312) (lf 1531963) (lf 1531963)) (lf 15504007367) (lf 3408183)) (node (node (lf 55528357437477) (lf 9150395804158429397038) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 8707556831907562078216) (lf 17114325179) (lf 17114325179)) (lf 140203907735783) (lf 3506547))) (node (node (node (lf 2617368583) (lf 1116999922052169780) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 1144050653250650208) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 6493992582353198022670) (lf 5839167571) (lf 5839167571)) (lf 17114816731)) (node (node (lf 11879456909) (lf 1026926277821235264) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 846775145766289422) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 7305793448880598712356) (lf 69825498701855) (lf 69825498701855)) (lf 3293453)) (node (node (lf 12684861581) (lf 1080950779504492574) (lf 12684861581) (lf 12684861581)) (node (lf 33539064504365) (lf 891820486345408580) (lf 33539064504365) (lf 33539064504365)) (lf 131956832239784) (lf 3227973)) (node (node (lf 8412526037914533249156) (lf 9298276001523035996206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115490054320) (lf 7305757404690416893960) (lf 106115490054320) (lf 106115490054320)) (lf 16175194289) (lf 107212853870620))) (node (node (node (lf 9740205152082650513412) (lf 13087014984) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 738665113665699848) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 8707709957593427836942) (lf 1761367) (lf 1761367)) (lf 1139548161054703804)) (node (node (lf 10182981046451145162756) (lf 6346436649659320827928) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564857) (lf 806241100657721370) (lf 1564857) (lf 1564857)) (node (lf 6913040483) (lf 8191237171017337569328) (lf 6913040483) (lf 6913040483)) (lf 3244315)) (node (node (lf 999886538786652302) (lf 9150449844055423057960) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187765) (lf 1112519963132674118) (lf 106115557187765) (lf 106115557187765)) (lf 1925347) (lf 3162463)) (node (node (lf 31339370061861) (lf 864793389479493690) (lf 31339370061861) (lf 31339370061861)) (node (lf 116561454579844) (lf 6493893502061884063756) (lf 116561454579844) (lf 116561454579844)) (lf 2056403) (lf 878296495538143256)))) (node (node (node (node (lf 1335431) (lf 92363808899083) (lf 1335431) (lf 1335431)) (node (lf 15772115119) (lf 1116998268757999680) (lf 15772115119) (lf 15772115119)) (node (lf 1925327) (lf 6936768482219049484300) (lf 1925327) (lf 1925327)) (lf 16980549861)) (node (node (lf 9887652997285959254020) (lf 1117018065000661092) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124835161333678124) (lf 1112467182681440268) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1794139) (lf 7305703371390492999706) (lf 1794139) (lf 1794139)) (lf 8523620417)) (node (node (lf 12416393353) (lf 6862999529118679597084) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 1112518861339328548) (lf 3825541145) (lf 3825541145)) (node (lf 15906676933) (lf 8707755023276515573828) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 2617548835) (lf 7822284272944942678060) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 6493893499862860808200) (lf 1564735) (lf 1564735)) (lf 1135037413930598572) (lf 3260781))) (node (node (node (lf 4630814725) (lf 1144021519279570988) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 136347495694408) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 8707754992490189996044) (lf 14966972615) (lf 14966972615)) (lf 2040053)) (node (node (lf 783713206245908614) (lf 94567664451628) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132504104607889) (lf 1071933684510515212) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698586269) (lf 8781713113267584204826) (lf 14698586269) (lf 14698586269)) (lf 3547567)) (node (node (lf 237595) (lf 7084360459103108497438) (lf 237595) (lf 237595)) (node (lf 11585104751532957909018) (lf 1071953475719815216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16175128805) (lf 3391803)) (node (node (lf 88255274414894044227608610) (lf 9297996778346138517550) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 7231862342004387381256) (lf 1581121) (lf 1581121)) (lf 140203773452463) (lf 3408249))) (node (node (node (lf 13355786375) (lf 107214866743354) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 9372081032898448162936) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 8191093037137563779086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2072701)) (node (node (lf 188435) (lf 131951059927112) (lf 188435) (lf 188435)) (node (lf 103916265447589) (lf 891811142040076302) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658228184424395685918) (lf 8191246171619522560036) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244303)) (node (node (lf 2080595983) (lf 774711499716657192) (lf 2080595983) (lf 2080595983)) (node (lf 35738221977645) (lf 1062957271447273523) (lf 35738221977645) (lf 35738221977645)) (lf 1925227) (lf 3162439)) (node (node (lf 6912548903) (lf 864790089333997620) (lf 6912548903) (lf 6912548903)) (node (lf 811075) (lf 7305793433487435923464) (lf 811075) (lf 811075)) (lf 1974449) (lf 107215269789760))) (node (node (node (lf 92918464454791) (lf 139651063988296) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702695) (lf 792708309194244104) (lf 11879702695) (lf 11879702695)) (node (lf 14430134471) (lf 8707745986390446866446) (lf 14430134471) (lf 14430134471)) (lf 8523604031)) (node (node (lf 2080579607) (lf 7084333434206809341976) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 1062947928685772826) (lf 1564851) (lf 1564851)) (node (lf 15772459235) (lf 8707755012281399296048) (lf 15772459235) (lf 15772459235)) (lf 3178785)) (node (node (lf 2080612377) (lf 1144006672785145896) (lf 2080612377) (lf 2080612377)) (node (lf 103916399665309) (lf 1112519964743286878) (lf 103916399665309) (lf 103916399665309)) (lf 62129722662957) (lf 3318163)) (node (node (lf 10920688686960707141640) (lf 1144016568389795898) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 98530627489893313900199942) (lf 8190993956846249820172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 1080971123154092056))))) (node (node (node (node (node (lf 286725) (lf 878304192388087836) (lf 286725) (lf 286725)) (node (lf 97318121808009) (lf 105559559307328) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035941177349128326) (lf 7231817308207136849932) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121131093)) (node (node (lf 756683911430455428) (lf 1144030866671910996) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040452263) (lf 1112496869227397128) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 8707863079980758712334) (lf 118211661586583) (lf 118211661586583)) (lf 1148553160883421374)) (node (node (lf 10671562903) (lf 1143997876692123672) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1112485875990003748) (lf 2023615) (lf 2023615)) (node (lf 59930162520133) (lf 7305793462074738245692) (lf 59930162520133) (lf 59930162520133)) (lf 3178789)) (node (node (lf 6510092319) (lf 9372026945722454507560) (lf 6510092319) (lf 6510092319)) (node (lf 106115557138605) (lf 5682227753418909384712) (lf 106115557138605) (lf 106115557138605)) (lf 13429788193594314407980) (lf 3391845))) (node (node (node (lf 873787397950718084) (lf 1135014319756378152) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128655344107682) (lf 9371972915721065496640) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695823) (lf 8781442889593360089100) (lf 1695823) (lf 1695823)) (lf 16443416757)) (node (node (lf 94567664820356) (lf 1117024662070427760) (lf 94567664820356) (lf 94567664820356)) (node (lf 106114751783081) (lf 806241099718197260) (lf 106114751783081) (lf 106114751783081)) (node (lf 12765696389844703002650) (lf 8707709964190497603610) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 8389533761)) (node (node (lf 85232590831888008332066826) (lf 864776896805077020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 1112492473865175088) (lf 12416622745) (lf 12416622745)) (node (lf 134706081079493) (lf 8707863110767084290118) (lf 134706081079493) (lf 134706081079493)) (lf 3309873)) (node (node (lf 15235063971) (lf 9371810775139363586092) (lf 15235063971) (lf 15235063971)) (node (lf 8523341855) (lf 8781289765007005958152) (lf 8523341855) (lf 8523341855)) (lf 69826438291503) (lf 3285391))) (node (node (node (lf 13221601413) (lf 1035935128356700206) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 1144046255204073544) (lf 15906250925) (lf 15906250925)) (node (lf 16040714383) (lf 6051225688587089690638) (lf 16040714383) (lf 16040714383)) (lf 8523833403)) (node (node (lf 97316511015053) (lf 864793392700719162) (lf 97316511015053) (lf 97316511015053)) (node (lf 434227) (lf 738668407637180430) (lf 434227) (lf 434227)) (node (lf 16913219740) (lf 8707655926492527198244) (lf 16913219740) (lf 16913219740)) (lf 3260681)) (node (node (lf 237581) (lf 864777996316704798) (lf 237581) (lf 237581)) (node (lf 16845856923) (lf 1112511166368432188) (lf 16845856923) (lf 16845856923)) (lf 16711999657) (lf 3277117)) (node (node (lf 95119098552483) (lf 9371810776238875213870) (lf 95119098552483) (lf 95119098552483)) (node (lf 532541) (lf 6936768480020026228744) (lf 532541) (lf 532541)) (lf 7584211053) (lf 3219847))) (node (node (node (lf 13356032135) (lf 107215269396544) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 1112466082901360648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 7305703364793423233038) (lf 1745107) (lf 1745107)) (lf 16980599021)) (node (node (lf 14161240211) (lf 1117018061578109028) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925874) (lf 1071934784022142990) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1144036915530088654) (lf 8781713118765142343716) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3195157)) (node (node (lf 6375596047) (lf 9371729708147047514152) (lf 6375596047) (lf 6375596047)) (node (lf 68723570810925) (lf 1071964475467087940) (lf 68723570810925) (lf 68723570810925)) (lf 16040960235) (lf 3195211)) (node (node (lf 15503515811) (lf 9371810779537410097204) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 8707754990291166740488) (lf 1613893) (lf 1613893)) (lf 2056437) (lf 126456924602470)))) (node (node (node (node (lf 548883) (lf 1116999920441557020) (lf 548883) (lf 548883)) (node (lf 11342749833) (lf 1144019866924679232) (lf 11342749833) (lf 11342749833)) (node (lf 745551) (lf 6493992581253686394892) (lf 745551) (lf 745551)) (lf 7852564565)) (node (node (lf 106507) (lf 125357412614240) (lf 106507) (lf 106507)) (node (lf 8781505959783715618958) (lf 1112511162878771208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711868569) (lf 6936714446720102334490) (lf 16711868569) (lf 16711868569)) (lf 8523849825)) (node (node (lf 14429642899) (lf 7084306414808068325404) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 1112496871106445348) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 13134604253569890156580) (lf 8191246184813662093372) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3309861)) (node (node (lf 6510092313) (lf 810742497369554988) (lf 6510092313) (lf 6510092313)) (node (lf 139101174472877) (lf 7231754255613330292744) (lf 139101174472877) (lf 139101174472877)) (lf 139104127639725) (lf 3408231))) (node (node (node (lf 2483101701) (lf 878307491996762156) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 9298239982621621616704) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8707709956493916209164) (lf 7449862223) (lf 7449862223)) (lf 974935)) (node (node (lf 9961448981879698046982) (lf 1144050657881211000) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390276241) (lf 882803942651101196) (lf 97318390276241) (lf 97318390276241)) (node (lf 1794203) (lf 8707745992987516633114) (lf 1794203) (lf 1794203)) (lf 8120967233)) (node (node (lf 102814874558611) (lf 1144000075715379228) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 1112497971423395888) (lf 16711688377) (lf 16711688377)) (lf 61029808365639) (lf 3473717)) (node (node (lf 24741763391523) (lf 1144008871808598060) (lf 24741763391523) (lf 24741763391523)) (node (lf 17114341567) (lf 7231817306008113594376) (lf 17114341567) (lf 17114341567)) (lf 110621361578709332299202606) (lf 3391859))) (node (node (node (lf 1006706695) (lf 107214464090164) (lf 1006706695) (lf 1006706695)) (node (lf 12684992653) (lf 1135039055815114848) (lf 12684992653) (lf 12684992653)) (node (lf 16107815056) (lf 7305604285601620901902) (lf 16107815056) (lf 16107815056)) (lf 16980599003)) (node (node (lf 11879456911) (lf 105562780532800) (lf 11879456911) (lf 11879456911)) (node (lf 1482931) (lf 806241099852414990) (lf 1482931) (lf 1482931)) (node (lf 53332690034775) (lf 8191201135623248773156) (lf 53332690034775) (lf 53332690034775)) (lf 3195149)) (node (node (lf 103914386186381) (lf 9298023791147809767454) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 1071960077420576828) (lf 35738222026797) (lf 35738222026797)) (lf 16712081577) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 1080959575597514798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304824) (lf 8707655911099364409352) (lf 106115624304824) (lf 106115624304824)) (lf 16175194349) (lf 3277185))) (node (node (node (lf 40134926082057) (lf 1116999922857476160) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637904994319) (lf 1112473779482869768) (lf 34637904994319) (lf 34637904994319)) (node (lf 2007253) (lf 7231970431693979353102) (lf 2007253) (lf 2007253)) (lf 139104664527037)) (node (node (lf 5704687641) (lf 702645111196188696) (lf 5704687641) (lf 5704687641)) (node (lf 417831) (lf 738675004706947098) (lf 417831) (lf 417831)) (node (lf 1144036915261587614) (lf 8707709976285125509168) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227927)) (node (node (lf 122606218043535) (lf 7084387486198430908456) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919622172) (lf 1062958371697426502) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16040943843) (lf 3473751)) (node (node (lf 8486285992611741450374) (lf 1144013269855109172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 8781713103371979554824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2056439) (lf 139651064135806)))) (node (node (node (node (lf 1335429) (lf 107212987695134) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 1026926274868412480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328519692063621130) (lf 8191093036038052151308) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16712114405)) (node (node (lf 1206980094170578948) (lf 138551552344160) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695672361) (lf 1071955126732570632) (lf 62125695672361) (lf 62125695672361)) (node (lf 136353804877976) (lf 8781388854094412939290) (lf 136353804877976) (lf 136353804877976)) (lf 8523817025)) (node (node (lf 204809) (lf 774704904257503260) (lf 204809) (lf 204809)) (node (lf 8120639541) (lf 999897534573559844) (lf 8120639541) (lf 8120639541)) (node (lf 130307497681093) (lf 8781650081564498575420) (lf 130307497681093) (lf 130307497681093)) (lf 3522857)) (node (node (lf 1297089473536049176) (lf 837764095133827116) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 139100905971869) (lf 8781280757807751200776) (lf 139100905971869) (lf 139100905971869)) (lf 1135039063399416036) (lf 3178861))) (node (node (node (lf 4630618117) (lf 1080971124496269356) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 9372081002112122585152) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827023) (lf 8707745985290935238668) (lf 1827023) (lf 1827023)) (lf 2023639)) (node (node (lf 81605370723245044522893318) (lf 86871083057182) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132503030833297) (lf 1112511163147206668) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569883) (lf 8781541976481743814682) (lf 14698569883) (lf 14698569883)) (lf 3162371)) (node (node (lf 981886983818403986) (lf 9372062967922403770396) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638710399003) (lf 1112511165563125808) (lf 34638710399003) (lf 34638710399003)) (lf 16040911047) (lf 3424567)) (node (node (lf 55528894308389) (lf 9297969756748374245422) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 8781343808202534502408) (lf 12819226783) (lf 12819226783)) (lf 132507192058031) (lf 3539315))) (node (node (node (lf 4764852231) (lf 1135014320561684532) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 1144052852273938528) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 6936714440123032567822) (lf 6107603027) (lf 6107603027)) (lf 17114816699)) (node (node (lf 11879456905) (lf 1035933477075992640) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 1112492471583473678) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 8191237164420267802660) (lf 69825364418591) (lf 69825364418591)) (lf 3326221)) (node (node (lf 103364630364300) (lf 1144001175227203614) (lf 103364630364300) (lf 103364630364300)) (node (lf 33539064504349) (lf 999906875724562483) (lf 33539064504349) (lf 33539064504349)) (lf 136354878750888) (lf 3260741)) (node (node (lf 8412526040113556504708) (lf 7084387492795500675124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 8191201120230085984264) (lf 1597507) (lf 1597507)) (lf 1974509) (lf 107213659177000))) (node (node (node (lf 9740205152083657170950) (lf 131954482479176) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61027123585039) (lf 1112479277041090568) (lf 61027123585039) (lf 61027123585039)) (node (lf 52232641372183) (lf 8781496933888400261134) (lf 52232641372183) (lf 52232641372183)) (lf 2089087)) (node (node (lf 10182981059645553180690) (lf 6641602569237720039448) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1515687) (lf 846761396367941658) (lf 1515687) (lf 1515687)) (node (lf 6778806307) (lf 8707746005082144538672) (lf 6778806307) (lf 6778806307)) (lf 3277083)) (node (node (lf 999903581552459926) (lf 9298023796645367906344) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187757) (lf 1062971569863491678) (lf 106115557187757) (lf 106115557187757)) (lf 2056427) (lf 3211615)) (node (node (lf 26940786647049) (lf 8855301948771138011194) (lf 26940786647049) (lf 26940786647049)) (node (lf 125357547602052) (lf 6936615359831718608908) (lf 125357547602052) (lf 125357547602052)) (lf 2056371) (lf 878297595049787416)))) (node (node (node (node (lf 1597575) (lf 954870334661230632) (lf 1597575) (lf 1597575)) (node (lf 15772115107) (lf 1135012667535917120) (lf 15772115107) (lf 15772115107)) (node (lf 1794243) (lf 7231916387398939181068) (lf 1794243) (lf 1794243)) (lf 16980549845)) (node (node (lf 86321394720901) (lf 1135032463510175844) (lf 86321394720901) (lf 86321394720901)) (node (lf 11216124835161333678120) (lf 806229005090111500) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6376087635) (lf 8191147086930162090010) (lf 6376087635) (lf 6376087635)) (lf 8389599345)) (node (node (lf 101165338640520) (lf 7084360458003596869660) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639529) (lf 1071946878650048548) (lf 8120639529) (lf 8120639529)) (node (lf 15906676901) (lf 8781541999571487998020) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 6644080675) (lf 864785692898099244) (lf 6644080675) (lf 6644080675)) (node (lf 4362592303) (lf 6936615357632695353352) (lf 4362592303) (lf 4362592303)) (lf 1135039063399366828) (lf 3309933))) (node (node (node (lf 9463472261) (lf 878307492130979886) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 139646433230920) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714439) (lf 8781541968785162420236) (lf 16040714439) (lf 16040714439)) (lf 2039993)) (node (node (lf 927828394321764486) (lf 1026916382216585262) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8855301943827497320616) (lf 1071955127001006092) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16980336797) (lf 6936768495413189017636) (lf 16980336797) (lf 16980336797)) (lf 3383707)) (node (node (lf 1946378253) (lf 7084387480700872769566) (lf 1946378253) (lf 1946378253)) (node (lf 12819341499) (lf 1071955129416925232) (lf 12819341499) (lf 12819341499)) (lf 16711999717) (lf 3440955)) (node (node (lf 88255274378863047984037892) (lf 864786790799114286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592317) (lf 7305649318299359805448) (lf 4362592317) (lf 4362592317)) (lf 8855513644349823500462) (lf 3424633))) (node (node (node (lf 10134610055) (lf 1135014320964337722) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 135800021213210) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 8707601871202370748430) (lf 1744981) (lf 1744981)) (lf 8389615725)) (node (node (lf 221203) (lf 139647641436232) (lf 221203) (lf 221203)) (node (lf 134702591025317) (lf 1112497969141694478) (lf 134702591025317) (lf 134702591025317)) (node (lf 105785658223678075989245982) (lf 8707755005684329529380) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260687)) (node (node (lf 6375596059) (lf 7084333443002902364200) (lf 6375596059) (lf 6375596059)) (node (lf 35738221977629) (lf 1062957276212330564) (lf 35738221977629) (lf 35738221977629)) (lf 7449976939) (lf 3227975)) (node (node (lf 6912532515) (lf 7822284277342989189172) (lf 6912532515) (lf 6912532515)) (node (lf 1614019) (lf 8191237149027105013768) (lf 1614019) (lf 1614019)) (lf 1007715) (lf 13087408200))) (node (node (node (lf 84122371432581) (lf 116561319559252) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819243183) (lf 1112485874110955528) (lf 12819243183) (lf 12819243183)) (node (lf 14430134423) (lf 8781532962685419290638) (lf 14430134423) (lf 14430134423)) (lf 140204578824415)) (node (node (lf 5838675991) (lf 783709904489005080) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 1071941381091909658) (lf 1466535) (lf 1466535)) (node (lf 15772475619) (lf 8781541988576371720240) (lf 15772475619) (lf 15772475619)) (lf 3211553)) (node (node (lf 4362330141) (lf 1026913080728879144) (lf 4362330141) (lf 4362330141)) (node (lf 139100906021045) (lf 1071986461069115443) (lf 139100906021045) (lf 139100906021045)) (lf 68727060930605) (lf 3342687)) (node (node (lf 10920724715757726105608) (lf 1135009369001033786) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217785703672605851654) (lf 8707502790911056789516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224480056518695862450) (lf 1135014318682636312))))) (node (node (node (node (node (lf 155655) (lf 878307490923020316) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 1035933474257174592) (lf 11879653541) (lf 11879653541)) (node (lf 40136939708425) (lf 8191048000041778364428) (lf 40136939708425) (lf 40136939708425)) (lf 8121131061)) (node (node (lf 756688309476966532) (lf 117660831187030) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12819226767) (lf 891787497708085256) (lf 12819226767) (lf 12819226767)) (node (lf 9076798001593970114710) (lf 8781650056275731136526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054)) (node (node (lf 10268893319) (lf 1143997876692320280) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 846766893926080548) (lf 1368215) (lf 1368215)) (node (lf 64328745918533) (lf 8191237177614407335996) (lf 64328745918533) (lf 64328745918533)) (lf 3195173)) (node (node (lf 4362313753) (lf 9372062974519473537064) (lf 4362313753) (lf 4362313753)) (node (lf 106115557138589) (lf 6051162634893771505672) (lf 106115557138589) (lf 106115557138589)) (lf 13429788191944845590572) (lf 3457381))) (node (node (node (lf 1089541) (lf 1144021519011135528) (lf 1089541) (lf 1089541)) (node (lf 128655344124066) (lf 9150620994035402981440) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989319) (lf 7231970430594467725324) (lf 6375989319) (lf 6375989319)) (lf 991351)) (node (node (lf 94568470151309) (lf 1135039060579942512) (lf 94568470151309) (lf 94568470151309)) (node (lf 106114751783057) (lf 792710508217499660) (lf 106114751783057) (lf 106114751783057)) (node (lf 1827035) (lf 8781496940485470027802) (lf 1827035) (lf 1827035)) (lf 8389402689)) (node (node (lf 85232590957989897477251082) (lf 8412580074508629049372) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 882803945067020336) (lf 16711622837) (lf 16711622837)) (node (lf 134706081079461) (lf 8781650087062056714310) (lf 134706081079461) (lf 134706081079461)) (lf 3326257)) (node (node (lf 1368227) (lf 1080958476085690412) (lf 1368227) (lf 1368227)) (node (lf 12953575611) (lf 6051225685288554807304) (lf 12953575611) (lf 12953575611)) (lf 110621361578709332567834702) (lf 3309935))) (node (node (node (lf 13221798021) (lf 1080971124630487086) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 1144050653250650184) (lf 12684992677) (lf 12684992677)) (node (lf 16174932113) (lf 6493947546356924235790) (lf 16174932113) (lf 16174932113)) (lf 8255135803)) (node (node (lf 9731956877) (lf 102264245846074) (lf 9731956877) (lf 9731956877)) (node (lf 483379) (lf 806234502782550030) (lf 483379) (lf 483379)) (node (lf 138553096568988) (lf 8781442902787499622436) (lf 138553096568988) (lf 138553096568988)) (lf 3293449)) (node (node (lf 499741) (lf 8412580075608140677150) (lf 499741) (lf 499741)) (node (lf 9224227824150620029082) (lf 1062952878165819452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16712081637) (lf 3309885)) (node (node (lf 95119098552453) (lf 95663954657326) (lf 95119098552453) (lf 95119098552453)) (node (lf 532529) (lf 7231916385199915925512) (lf 532529) (lf 532529)) (lf 62129856946225) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 1026927930309902400) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 806222407751811080) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 8191147080333092323342) (lf 14295916741) (lf 14295916741)) (lf 139105067180221)) (node (node (lf 945853788618670227) (lf 1144039659342381156) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098979476296319140) (lf 1071955127135223822) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1004422578034032798) (lf 7231970450385677025328) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227925)) (node (node (lf 6375858207) (lf 6862999535715749363752) (lf 6375858207) (lf 6375858207)) (node (lf 95507501207548606221221916) (lf 999907976914124870) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 15906726115) (lf 3293515)) (node (node (lf 11745419399) (lf 1080962874132201524) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 8781541966586139164680) (lf 55531042054213) (lf 55531042054213)) (lf 2007267) (lf 131954482741360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318951071772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 954868680561950784) (lf 12416589993) (lf 12416589993)) (node (lf 647179) (lf 6936714439023520940044) (lf 647179) (lf 647179)) (lf 7852564533)) (node (node (lf 122891) (lf 126456924258400) (lf 122891) (lf 122891)) (node (lf 1450033) (lf 1062947927477813256) (lf 1450033) (lf 1450033)) (node (lf 16711852185) (lf 7231862351899992031258) (lf 16711852185) (lf 16711852185)) (lf 8523849793)) (node (node (lf 14429708439) (lf 6641602571436743295004) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 891802890870874148) (lf 4362543157) (lf 4362543157)) (node (lf 15906676963) (lf 8707755018878469062716) (lf 15906676963) (lf 15906676963)) (lf 3326245)) (node (node (lf 1297071879068287000) (lf 8412526040109193527340) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 139101174472861) (lf 7305541231908302716936) (lf 139101174472861) (lf 139101174472861)) (lf 139104396091621) (lf 3424615))) (node (node (node (lf 4630585349) (lf 954870334929666092) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 9372026958916594040896) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 8781496932788888633356) (lf 6375989263) (lf 6375989263)) (lf 2040055)) (node (node (lf 9961593097067773902854) (lf 1144052856904466556) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132503030833321) (lf 1112496869495832588) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070931) (lf 8781532969282489057306) (lf 14967070931) (lf 14967070931)) (lf 7584096321)) (node (node (lf 837756402579759250) (lf 1116978477548699676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 999895880608145456) (lf 12416524441) (lf 12416524441)) (lf 13208400242012121219110) (lf 3522869)) (node (node (lf 29139809902627) (lf 8855464070661142249516) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819325103) (lf 7305604282303086018568) (lf 12819325103) (lf 12819325103)) (lf 132507192090855) (lf 3424627))) (node (node (node (lf 4764803079) (lf 1026927929504596020) (lf 4764803079) (lf 4764803079)) (node (lf 15906349229) (lf 1144046255204073568) (lf 15906349229) (lf 15906349229)) (node (lf 1966224) (lf 8707556835206096961550) (lf 1966224) (lf 1966224)) (lf 16980598971)) (node (node (lf 97316510998665) (lf 963875883037933632) (lf 97316510998665) (lf 97316510998665)) (node (lf 1532083) (lf 1112485874513608718) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 8707709969688055742500) (lf 69825498701911) (lf 69825498701911)) (lf 3244301)) (node (node (lf 10537361549) (lf 9371810767442782191646) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026781) (lf 891820483057057843) (lf 35738222026781) (lf 35738222026781)) (lf 136355549855972) (lf 3178821)) (node (node (lf 8412526040113757855906) (lf 9150620984139798331438) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304816) (lf 8781442887394336833544) (lf 106115624304816) (lf 106115624304816)) (lf 1974511) (lf 3309953))) (node (node (node (lf 9740061028098481635332) (lf 1135014321366990912) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123601455) (lf 738665109102297096) (lf 61027123601455) (lf 61027123601455)) (node (lf 16443416773) (lf 7305757407988951777294) (lf 16443416773) (lf 16443416773)) (lf 16980549821)) (node (node (lf 5704687645) (lf 7084261376612771282968) (lf 5704687645) (lf 5704687645)) (node (lf 93696104730989123072213014) (lf 806234503587856410) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371950412022486253726) (lf 8781496952580097933360) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162395)) (node (node (lf 122608365592719) (lf 9297996775047603634216) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714816837451367415836) (lf 1071965570347876403) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16846282987) (lf 3539287)) (node (node (lf 1384489) (lf 9298185932829023305780) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 5682236762817187397644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023635) (lf 878294296514854936)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 15772115117) (lf 1035933474257371200) (lf 15772115117) (lf 15772115117)) (node (lf 1695939) (lf 8707601870102859120652) (lf 1695939) (lf 1695939)) (lf 16712114389)) (node (node (lf 1206988890263601156) (lf 139651063988320) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11215908654132681343016) (lf 1112519958971924488) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16644751512) (lf 6936768489915630878746) (lf 16644751512) (lf 16644751512)) (lf 8523751521)) (node (node (lf 466969) (lf 9150359765465805717532) (lf 466969) (lf 466969)) (node (lf 4362543145) (lf 1112511164757819428) (lf 4362543145) (lf 4362543145)) (node (lf 130307497681061) (lf 8781713131959281877052) (lf 130307497681061) (lf 130307497681061)) (lf 3408175)) (node (node (lf 1297089473536032792) (lf 9150422824656682041388) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 139100905906333) (lf 5682236760618164142088) (lf 139100905906333) (lf 139100905906333)) (lf 1080994218402152620) (lf 3195245))) (node (node (node (lf 303109) (lf 1116999921515298860) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 1144030862041055304) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958095) (lf 8781532961585907662860) (lf 1958095) (lf 1958095)) (lf 2039929)) (node (node (lf 87420906365063) (lf 864783497096069160) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 1062947927746248716) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846119067) (lf 8707863086577828479002) (lf 16846119067) (lf 16846119067)) (lf 3227907)) (node (node (lf 981886983952621714) (lf 6346436652957855711262) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 67624059232283) (lf 1062947930162167856) (lf 67624059232283) (lf 67624059232283)) (lf 15503777959) (lf 3473719)) (node (node (lf 55528894341157) (lf 7084387489496965791790) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 6493992579054663139336) (lf 17114325167) (lf 17114325167)) (lf 140203907735759) (lf 3252619))) (node (node (node (lf 4764917767) (lf 1144021519816441908) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511117) (lf 9372063014101892137072) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 7231862345302922264590) (lf 14430150867) (lf 14430150867)) (lf 16846119099)) (node (node (lf 792713258540826760) (lf 1135012668878323776) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4094074917) (lf 882803942785318926) (lf 4094074917) (lf 4094074917)) (node (lf 105784551419033653416149022) (lf 8707745998485074772004) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162383)) (node (node (lf 1302559) (lf 6641602578033813061672) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 999906881429028932) (lf 68723570860085) (lf 68723570860085)) (lf 136355549855912) (lf 3293509)) (node (node (lf 8412526040113757855876) (lf 837768493180338228) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 565315) (lf 8707709954294892953608) (lf 565315) (lf 565315)) (lf 16175177905) (lf 107213927612460))) (node (node (node (lf 9740205152083657170948) (lf 136352529055816) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11142328850567662002214) (lf 792708304630841352) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12618104422856248672278) (lf 7305793436785970806798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523833439)) (node (node (lf 10182981059645553131524) (lf 7084324427007554584600) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1515671) (lf 882803943590625306) (lf 1515671) (lf 1515671)) (node (lf 106993846205060452603936802) (lf 8781532981377116962864) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3293467)) (node (node (lf 999903581552459918) (lf 9371810772940340330536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187741) (lf 1071978769118249054) (lf 106115557187741) (lf 106115557187741)) (lf 1941613) (lf 3277151)) (node (node (lf 31339370061833) (lf 9150449853951027707962) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 7231763265011608305676) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 878307490654584856)))) (node (node (node (node (lf 1335443) (lf 107213658783784) (lf 1335443) (lf 1335443)) (node (lf 102266259734690) (lf 1144019866924875840) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925315) (lf 7305703363693911605260) (lf 1925315) (lf 1925315)) (lf 16980549813)) (node (node (lf 95117487743109) (lf 1144039662764933220) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835161333661736) (lf 1112473779751305228) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8255168603) (lf 8707655920994969059354) (lf 8255168603) (lf 8255168603)) (lf 8389599329)) (node (node (lf 1269787) (lf 7084387479601361141788) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 1071955128611618852) (lf 8120639513) (lf 8120639513)) (node (lf 16443547845) (lf 8707863109667572662340) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 10699552943005363372067) (lf 8412580083304722071596) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4228341807) (lf 7231763262812585050120) (lf 4228341807) (lf 4228341807)) (lf 1957999) (lf 3342701))) (node (node (node (lf 11074084997) (lf 954870335063883822) (lf 11074084997) (lf 11074084997)) (node (lf 11879686309) (lf 1144039658134208584) (lf 11879686309) (lf 11879686309)) (node (lf 13893165199) (lf 8707863078881247084556) (lf 13893165199) (lf 13893165199)) (lf 2056315)) (node (node (lf 927837190414786694) (lf 864790094165835828) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8855234388183685070992) (lf 1112519959240359948) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16980287645) (lf 7231916400593078714404) (lf 16980287645) (lf 16980287645)) (lf 3178761)) (node (node (lf 4093878299) (lf 864777994706092062) (lf 4093878299) (lf 4093878299)) (node (lf 12685107355) (lf 1112519961656279088) (lf 12685107355) (lf 12685107355)) (lf 15504023721) (lf 3473723)) (node (node (lf 88255274414891845003001860) (lf 864786792409727022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222010417) (lf 8191093033839028895752) (lf 35738222010417) (lf 35738222010417)) (lf 9372026984762365821102) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1144021520219095098) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 135802302988339) (lf 130304812884133) (lf 130304812884133)) (node (lf 5704933445) (lf 8781388847497343172622) (lf 5704933445) (lf 5704933445)) (lf 8389566573)) (node (node (lf 679955) (lf 138548129792096) (lf 679955) (lf 679955)) (node (lf 134702859460773) (lf 999897533097164814) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202699612375) (lf 8781541981979301953572) (lf 140202699612375) (lf 140202699612375)) (lf 3293455)) (node (node (lf 2080563215) (lf 783718700582027304) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311925) (lf 1062957272185798724) (lf 68723839311925) (lf 68723839311925)) (lf 7315742819) (lf 3408201)) (node (node (lf 6912598055) (lf 864790090944610356) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 8707745983091911983112) (lf 1630403) (lf 1630403)) (lf 811091) (lf 116561319952468))) (node (node (node (lf 92918464454789) (lf 1080980471888609364) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702671) (lf 846751500763291656) (lf 11879702671) (lf 11879702671)) (node (lf 14967038151) (lf 8191246159524894654478) (lf 14967038151) (lf 14967038151)) (lf 1148555360443678942)) (node (node (lf 5838725143) (lf 9371729699350954491928) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 1071955127940530202) (lf 1466519) (lf 1466519)) (node (lf 15772442787) (lf 8707863098672456384560) (lf 15772442787) (lf 15772442787)) (lf 3277089)) (node (node (lf 6509813789) (lf 1144006672785342504) (lf 6509813789) (lf 6509813789)) (node (lf 103916399599773) (lf 1071986465699643500) (lf 103916399599773) (lf 103916399599773)) (lf 68726792429613) (lf 3514795)) (node (node (lf 10920724719606218145800) (lf 9298185936127558189114) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217821735768159698950) (lf 8781289767206029213708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007157) (lf 1144021517937393688))))))
set_option maxRecDepth 524288 in
private def p25817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a06318868088b70f8422d46858c621a12073c2d301cd0b9616682e49a6b18cc69a45398c6614e2696c60f1a59100e1ef84028a030f8c28043f187ba0fc21fac3dd07e9121e31a84869c6b10e471a4d8f8496363a6bfc3dd1afd3a5624d8e9388ba130a3bbc7a50eed37d60468df49d2308fc4b64e8f8ea21b02746c23f03a136960e686231b4939de2558e769bef00fc6fb4db3887636ca745c41909851e9e3bd87a69d13144428f85fc9d0f19e42d541af835e03c2742c0350476142435c4e838c9e0892740c52b0aa539fe2ae85aa9cfb36042c14e7b807a028a045c45d01151b263a586c8811711cc088849281130224008808a9cf3186c33943f387ba11ac02383f29be7013c6f941d784160c320e7c1d7002a073a73bc4a90bf91ce6177874d0e711bc63e286f09c3f15cc70f454f861a017c14180c083c712642ac81e30a9d39d62ac855709f214e2739c6130ce537161ee80411b8939c61ee83f29cdf1b04366c7c50d9939b61ee804707e939ae08a80709cd312b42114d39859e34e2733c86510e21a4c4364e65894e130a731c6530d0539866bc829a9cbf0a1c1864347859e0ec41a34e5d81421f6a72dc2cf068d396614585710441395e37f818e8ddf1bbc07987c30dc539561e0829a9ca715d42fe4e51834608923c7c7bf0f1d1c9e3a587269c9f115c2fe47ad8f5a1782726c111031d392e00c81369c93006c0e84e29851615c47144e479c6e17f2372c01d084501de3e286e480eb01dc00080749c8b0ccc1b34e438da21bfc0cb4e4181a2112a71fc5cf089138f607b86e78f6e1b9a71dc4fd09f6155271cc1a303a538de1f18573084538ce2ba8e329c6b016406580bc9c6715cc2fe4e31822a1034717c18f0dde1f0c37d4e2d80b2030c05f4e2b884615be2b7856d0bf938a6113801b0181389e1ee804107e9389614d819304ce388e0ab80c09c4303040b581549c3f06a41134e118086384270ec3e30bf9386e0d1821e8f2f1f143cb496f834607323a1c7c50e8525ae4b7834b12d51e5e3cb85849c330cac1e44e17802604d26c1c2491b05385602181a31c0d372e25981368e8b01640658d3a8dab1e943a2440f8e961b52206c40f081a372a709c46b0985384612480a89c1f04540c746ff8f4a1bfa706c5711bdf089c6f782229c1715c41138023084538262b884229c0f09240e64e05851615c44b64e038c3a19ca700c059018602f26ffc571044d37f6014809689df18d431884ee9bf718d431884e49bf305bc1db80c09bef068c0124df5812e1b2c3e186ef0282372a6f9c02900e537c619f81329b8704f46ed80dd1b851bd63d286f49bdf068c1324ded8082021a6f5c2471bd3068c0e84de7846a37966f080969bc70b4c16880249bc335042c24ddf83ea06e26eec53508091c963bd87249b7f00d46df4ddb811a00c40a28094838f076c0e3479d8062026c6a0858289db1dec3ce44e989da106427445b78836108427345b18b6e16c421147318c620ecc39846838c621a0a6ecc3810c9e19ca6ebc2cd064a0b9236bc6d70f861afa3b4c76908291b0e3db86c29bab11742604dd38db237463e287969b9f12840b481249b9b0c0c1e84dcb81ba04926e4cdbd012d371e36c87518f8a1d426e2c46b07e5370e0928dc19a8a1b2a6dfc09507d236f636a874b0eb136ee18381709b7318ac0e34db7860604726dac50f0bf936ce23f84e69b6311942fe4daf87560f426d6c61b1b451cbe19483ad05720f2a35dc6bb0e5d36ae31886490cfd1dae3e3876a9b530b341c483210c3e0b92389c7ab0e251ef63df87bc85d30b341744da78c9219ca6d2c2cd06420b926d1c58f0ce5368618e8627058a181c0d8863905b21cac3dd4177877205c20b9c173060605da6cfc6cd0f8a1bf26cec3ad07a1366e1ca84c08edb1db43c8c7ab0f211cae3e3872a8e63195434146bd8d7a1cc4177478b8f961e2a6ccc62305cd365e0e685289b2b0b3c31886550bf90b8e16682e285cf0b341734d93873e190c19cc2c70671364632486809b1f15ac4b6c1a3044106860d081ec8dd31e94374490d895a04c2170c2cd05c10f4e486896906aa25b21e7c3d305e60f3a6c6c97712e21a4c4b94d8b943e293c3558a529b130eb43414d8788fe100a6c2c2611b07010c0524d818f321d4e3db87529aff01141fa440587be10126bec0450149094e12980a48e371eac38d4d7b853235e636687c50e3d078e19781e29aef0a042de46b9812e1b3c35c875307d535d619083cc9ae70f5c284803b07d535c630d85fc9adf15ac2114d6d80760f5c1f581c11ad71d5c386c77b0e1935a62e685650b2d359e13880b09acb10e42264d638966108a69fc0331a7e025a6b0c4370b9e113204bc08d012d357e0698d589abb17542cb4d5b807607d4203804f00e502c604780b09ab3090c0524d5784fe02fa6aac32b07a11d6e3e1875a9aa7171c2c1472985de1ca43e587309aa301540584d4f841a02126a6c5cd1a9710dc2264d498d96351e3e186d69a8b1f0c3774d438de21f1436c4d418f3a1dec3694d3f837a34f636787098f6e1c2269dc439017d11de20d844a88a7114c23b41e38c66078c1864d39876619541a34d37888a03022ddc6310b7634d60f485389a67168c0ef82769a63121c08484989a5f13cc2854d2d861e0b140db835b05b1071e279852e838b107c0e281c70049) (q (ReplayFast.packedGroup 6 0x3a427d2c6070c4d396e1d38e5a9f47018421f80be9f430edc2dc8d909f3f16c43404f9d872a375a7cdc5650b313e6632486829f2f034c0534f9588660fc4738853b002210127c9c5d508911106253844108453e460198f8f8476025a718ce310a5d3e362568ca49f17130c264849b0cb61c0c3ca858484a7010c1294f8988363e1e2db84e507721a027c2c7130e593dc62538f709f0712b42614f818842130a7bfc02b1cd53df6232846d1de13dee32d84c49ef33a9c35f45518c5e15427bbc00f0d9d1c3e387879e9eeb053c6524f73809e3c1e0148f069ee3110c2734f6f8052160c7b6cd41012d3dae0be829a9ed3351c38e4f67885e05940594e2b87be38aa7b2c019010d3d8e25981789b8f00bc21584071b9e371c1f54ee38ae23b8a74ec407005e3a727a3c51b1afd1b2636480729d3b356c2848e9c896312c47a3473389da1cca7b0c4b108453d7e01d850907dd3d7602a842b015d3d6e18381789c0338041da8e2c9c5710f47154f5984e202ca7abc41b04493d5602d8f4c819f00f40674d678862359a7a9c4c5098618747a8c64b0bf93d3e0308f4d87be18e27a5c0dd1e5d3d2632a83b30d01149612d80a488cf15d423345158a2a14942fe4f478aea108a7a2c15b086202cc7a1c5a90f4e1b7a206c04d08193d06015804d1cd61b0435f86f11a8e103279fc15b1b9d356629181d281d303a40e040cf819e356279ec0451e7711ac7384f398a12354e2ae8d52819301640644f378222021a08cc11b02320c3279ac4a71add3cce1f388669cbf007c06c81d305aa03c26abc2831cbd03260648d569c47388c0c74f3182ba12843d547418e821782797c15d1e5b128409241af835e1ad2783c1451e0d3cae02e805f06193ca61ef8d6e9e0f3c1c04a4f278ab6108a388c01b03a51af635e871103fd0d0e1a183450d013c962df853b0b813c8e78c819183223c8637f86dc9e3f146c1f84f1d9a8e3c662178f18881b056c20680ae9e3703740794f1982ca02ba78bc759081e376a78ac56b048a175c2cb4f1388f2116a788cf090db13c3e02a842b02b604f4786c0af1a920252746c1a31d193c2e02680709de73bcc04a4f098d9a376a6b1c5711ac53c1e36786c31cd53c16110822503c20ebc1464f03844200540544f0184c2010c0544eff84a202a277ec6e90da13bee11680969df3156c11345018352140277bc42f02d202ca77ac3a907953bce6de83ea9de315a42b385fc9ddf188c1744eed81ba05043a64eeb839a074429382e49dd30ff4133852b0b793b9e2568d6e9dcb39dc2fe856908453b8e14582269dc310543ba4edf87ba108a76ec1ef00e53b6e74286d700dd3b362178ecc9db30c9c1724ed7895612b472d4ed58452025a769c4b50bf91dee3c6877b0a153b4628c850f1cee131426186651b613b3e0a08e989d9b05a40574ecb8ad6165a764c24b0b2d3b1e12880a49d8b092c758c1a3041a3ac2761c6cd01353b0636c86cd01313afe31282e49d7b1b2c04d4ebb876619543434db58a3236d275cc79105dd3ade72d864f0bae1662742c4311d0911be74783e888cf119c23785fc9d6b1d6420780949d671b2c04a4eb1807e14740e84eaf8bae14742cb4ead875e396a755c6cd01293aa63ad86be868f195c1a34ea79a8e02ba752c5f70a513a8e29a840087eb0fd473884670c4214442fe4d638882358a05acd4301693a8602d80249d3f11fc20041998442088c0cc8333001e1bcc0944e9d9d1e0faa74dc6d90de23a6606e81249d2f1d6c1fd4e85809a359a718c7810f1938a621f806104ce0302703c2671d2137de06e81289beb00a404a44e98b4e0ffc33a847309d1377625087869b9f01340574dc3846a37f26dfc2350f95361e02680b09a63106c11047cf887e018406047cd8a82125a3e5c031012d1f1e10680868f8b067c17747c384e235423dfc1690e9a001c05747b78aba09c42d540bd887e018405e47b580b60f7c6fb47b386661ec62228e288f5f010c70347ad811a36fa3d5c0911b851e9609d8e308f3b02343ce46b9806a1ae23d0c6351a611e1e0188df48eff0f5c742474d8122373a0e3c62b038d18e621d8d868a6318ac298452f8c5614ba1f4c3d707d10fb61eb83ec87df0f5c1f743eb87ae0faa19dc2c70675114e31684528c4f189c31c43ff87b20ffa091c091024504a60488128824f024409343fd87b20ff2092c091024902ce04780b285b30b1416c40ad811e02b205ac08f016902be04780ae87f70f641fd4095811a025204cc08d0131026e046809a8e9710f46ee47418e9a1d0238ac74d0e291cde3df87368e031efc38047498e961d22387c74b0e1d1be63a586f88dc31d2c37044158f8a1052383c7c50e0d12963bf84a4833f1eac0cf47858f561e1a3b0c7ab0ec11e063e387ac8ef71f1c3c2473b8f8e1cea35bc7cb0d6d1dce3bd87ce8e8f1dec3a347718f4a1f32080c7b70201003e3db800e8ebb1edc3ae47038f861c0a35ac7c30d691d9e3e187a08ecb1f0c3b945e18f6a17823b1c7b30bc11cde3d785e08e6b1ec42f044f78f0213da252c771094910563b284148e671d9c20a47038ec61052177c73705dd1c0639a82ee8ddb1ccc177419f8e06067a35bc701033d04063768100801f1adc00746b58d6a003a6a8c42b011e35426c8c6311b2136263188d8888030f7c200467f8c6219fa343c6310d0d) (ReplayFast.packedGroup 6 0x3440638bc118ba3d046498959829e3e0a2f1cced0bc61d0e1b68723821212422f1c229039e331416b896913c1078e309866f0c361874335861f1f1a0fc449e835503c608a424c84910212178c67683cf06da073c66282d71ffa27722f1c61d0c2619bc30d866b0c3e3e341f8893d06aa078c24c8491021208a42f183cf06da3e640e784f11fd2344c616836301a2343c2038bd68bc71874309866f0c3619ac30f8f8d06aa078c24c8491021208a4118822b0bc6305c1b681ce8bc71874309866f0c3619ac30f8f8d07e224f41aa81e3045212642488109079e3e641b681cf09e2338406883631782101c66e436d81020cbc08e435586aa0f0c8034355878a33b20f1c6130cde186c30e866b0c3e3e341f8893d03c612641e783551f3226442788921014233fc611836312b233ec2038bcc83c7184c30e85e913b2078a10bc433086a121a0f1c65b0c2619bc30d861d0cd6187c7c683f1127a00e42f58499079e0d547cc89911242028425e815506da085c2e181e286db1264088871f0e461b343a186ff013630b41b684f1031e0ccc61f815706c604dc61d8013080e24ec0408b92842f1874309849905360a7c2f181ef0c3a184c24c866f0c3619ac30f8f8d07e224f41e783551f32264449080a104ca24ec25e81551fba004c00b8e0901ae108c10b84f1026e05ac695499193360f9c4cf43558cde186c30e866b1f1a0fc41aa893c8bc707bc337861b0c3a19ac30f8f8d07e224f413382710bc626441aac1390986129c256861d0c360f3c7cc835509e2344a4c8c991185a031c6394991879e3e64490899117fa02840e78a2505ae31724c8c3cf09e2031c71f8155187e38e40b580110181178e0f781110cb619bc30d861d0cd6187c7c685e70bd617a42f180930f961b4c36887470dfe284c4c882651276068c00980111c460db4199822708423d4c0aa8ff7026d403633c85a69c4704447118c72942704e40a58a12932307bc30d861f039e3e34335866f144a264466781b5079e267a4c8c6d10dfe1b4c3a381110c3e19ac309865b06da26441998c5d043e006c7114ff782ae063a49ecf8d0c3e19ac30d866f0cb633d468483c3127a024c01882310296026c36986d10e4a1d1c37f836d06e20ccc16b8cd7201a0a6c14f826703de073c49d8011002a00fc706822717be348c20d827118f63fdc060500d8b8617246919005886e112249ecc35200a335c0218249127940168028c351a1233d411582d7144a02841e7891c93230b5c1b889910d5a26324b4c1b312d1402e0268f069f1b17a4309861d1f19078e24c84910212078c2ac82f3010204727ccca1507ce283a7c6c5db13b2112272dcd9f1bb538fe6118c1704ca0f0c16b822b1315243e16b822b121d28961e7898a942705047c684c29403129c21d84e493eb10dc71f49d9886610d43d0c7a109212566040807d13b225624f8c04f080e01c24acc0931276073c7eb895893b3024c0f7893b039e3f5c4cf899b07ce26624cbc42907f5264e4ef81b7142924f60d181d4927738e4132436388fe12421acc5db08910d5630f86130bca24ec1aa83590316278a1accffb1cb626441ac89d886ab0d741aa8363127a3fec72d8996927b27dc1a3817f129524ee30f861d0c36179435686930d5224ec1aa836313260f3c49e8a13144a0f9c506493d9f321cc41dc817f1279264e4f88a010e6227d415a8992940328bc15a89a493e3400c72d82bb075a280249dc93b079e400c15d83ad13e124ee4f28f99077205fc49d500985760f3a803c3c719d940160a38d089d4704f47d8492780c210fc2014923887a3a8a490c92112460f9c493500386560f32800c0110e213ffe21a844a9b6f0cac6db83cc9ffb0f9c4f04ff58c3a3fd27fdc2b1079d3fe60ad81229fef055c7074ff58c2612627f9c47308563eea7f8c04f0d693fbe0b48dce9fdb052c04a49d5829608dc04d491387721a121b0c36106c60d644ea491192223fac487834b12253fae488834f06aa262a4c4c04d1ef201ca37ac0dd00621bd40944911922226241ae89929a733f5c61141079a7216fa081c10702060092144c035012d0a16142828906193fa611a8fd69fcf31ec68f8cad0f7f35146a3842f0f7d35ae1f58d6b03853f962878e769fc718d431784949fc3013402a8b8e9de700d47794fdf85a206a473b4fdd834600fc0e946f58dea1b4404d4fdb8c4a0b9a7e4cfc918353f6611e823b19793f5e7eb8ced046e33127ebc231045a333a7eac22b182d02b602680ac9fa711b473b45e18d7617827e8c235045e08cc6074fcf80aa01345e44fcd809a01ca7e5c421015200541124fc98472303235cc3d70d71350e06e8d429def0a6c7b48d509a873bdc3a6cd430e9918e61ef8f550c72018406b4ea7809a3a9c3654fc7846a171c2c24fc582ae139a7e1c05507f93f0614d871f0e3a1b346a38097000202b27a0c13b1e813d161388f4483cf04f411a8098810b079c14683b5076e13aa041c083010a078408c4fbf8872112a7dec67909b1095e0a98257014d37866f0809a9f7701541fd4fb984a23ede2b582249f6b1b4c36f8097000202ba7d9c04f07f53ec601a8094881b045409d80dd01e61b8c6a38d4508193ebe0088019095a053c2118135042e02a27d6c33f026919362a381d08c97192c32684229f57004400d81d49f53016c3a54fa78ae2))) (q (q (ReplayFast.packedGroup 6 0x8244b682850b72129c24084e4888315c42ed8cf5078e01745ef803d01a23f1405185b70fb61102042c085195a1f1409e84e90e86346c02a8ec1015d13a602e8bdf085613a2042c7c5086a176c67a83c700ba2f7c2e184b316b6034461a80850ae2358c1ef801d002e008c68d842b00aa02bc36f86dd0e4a1bfc5af829b053e099c0f78e0b010e0cfc0888d090292063a5afc22904624084112408580ba2f7c5ad80d1186a12cc3e284350156176c67a83c70b86348c21882710a5a02cc114822d04621b7466b8d090dfe00fc10681a3067e051410f818f010a3cda5adc7c50bb633d41e3805d17be170c2e78d23086209c429680b304521b7c36e8fc50e4a1bfc61a829d03de02240a28e4c8f8b1d0c68d80550856056c65684b302ae10d427585cf0cea176c67a85c31a460d0c1388137201e0084793474380ba3d545ef40bd80ba2f7c2178427017916de1c583ce8a5b02cc7b4829a817b31ec05e8d1a89d33d5468d4209807e0b6c10481cc85330a6418b829a87f734241188c34868f08ac72a425d82a60972137c0331df5084e2568fac834319bc2fe405d8bb633d41e385cf1a46176c67a805d18f63a1436c86cd086209c4026902d042630d401485c303e20a6c66b82311a120684807874304dd06862ed8cf5042630d41188d09045200a42ad809513360684656426f96ba2d8433a86791a3e129c21a84e51c6e1314261866f0cd2393a10dc4a7086a13aa0d0c213028230d2090c4ad02a237c202ed02d0bb633d41098c350b86017466b83c703e101760d185db19ea3efc1e3821b1a1201741098c3500522d745b0826f022a05146ed86d10dfe065c2788d1f1ee2120409081a084df091c0ab80b9043e0ccc19f8cad027a02543658d4501ba048a0d0c2471aae07dc10f822104060684210853b039e0dec1be84c48437017421c902d0bb633d41098c350b86086a090c05d087240b42ed8cf5042630d42e181211a12086e11883c31bfa0a6c36882670dfe03040ab81491c1d048610582f500ba10e42e78d230bb633d41098c350b862d745b082db078e09bc00b8247039e04540a28ddb0a42144c29d86d30da239dc20287a70dfe108c68d818f0ab610a40ab821b018101762ed8cf50022006c02e805f024234241e3826fa05a084c61a85db19ea170c5ae8b6103e2335c123901d03ef0c346ab833d043d07c60fa822d053d048681685db19ea084c61a85c3069208c41e18dfd053e1b4437f81211a3e05141e784f1032e01b45024159895a0d1a090c5db19ea084c61a82311bfa1b4437f86cb0eb61b4c3d3902d0786173c69185c3053609bc367829f00c2346c21483d9003a10e404684a70846156c3818121016e11da090c01d0872129c211855b0962176c67a81f103ea07dc2e78d2300c2346c21483d9009600641098c35005202342e18b5f16b6051427585b709d23e7c239852d07660fec09b806d195a063c09081590f8a003a817c061004940b638f86cd042630d4014902b828a0252812c1d50a92073280ec2db0416073210dc42102ae10e4133821b0b5619d42758d1f204a054480e502582ae04cc80ec15d1959084e80e8cad202a31ec2ed8cf5204a335c02185cf1a463a1413886df0e4a084c814c14f0151409681290278b9e348a812c5db19ea07d480a8c7b0b863a1413886df0e4a0f1c14e50239d0a09c480f5021867e34223d2c14302b60f0408a87a49fdf10bc7f7492388fe248a80fcf6905310976021825ca03b176c67a901518f6056c1e3811502761e963d2818f1e42373a80dc0c71b05170620f85c084bb097405450199d523dfa80bc1150782065a80ac0c71f7d3e8e183821485c30c9417042138bb633d42e1822904ba395468440bd819602f208cc5710b8102f6030843f16ba2d847d180bd076a100c202848303d20c3408c8213011110ee21d8e9ea01f403c0584e6b809a373c36b8e6aa027107c01240c5848603127bcc05102be02ba038cf7900e140460268f7e9f3310c40b286791f323c62724c0111c91403e36f87a70b55401e21489909d1b00fc7464ffd88663fde02d84049fd3087c00f81349a77016469d4fc5807a02927ccc6df0dba1e9c3bb84d909b6104c23985a70a5610027c6c1371f07007c10f4f75829e39ea191c32305c13ba6123896c84bf097c2b5899a9d6f149c28b85fc87430b1c1d087389d27076c298c4f30a6138fe0b289889c5b0cfc11144b587c2039425a81310846055c21280ae93b310ac4ec4e238baa1132700c24b1ca134c602a8d470eb63ba405840c5818a09fc0528011002a34c405f41a583a2073c0d282df0bf93706110822504fa3ada512c263014d094e0698252942710cc7204a0b807a09340524a038292026a061c059018638b4700808293c300d41f449dd88d60fc24ecc75b1a8e01547dd80af08e63f124cdc1a3067e08924c9c4330895264602783fc92d308d404b493d82723a4a3a1c13901291c8e6e080948bc703fc22941099f1a19ac33783550cde3e341e781e30c26186c30e866b0c3e0fc449e85e50bc60f3c4308a051416276c501849113321a4c35480ef02122834504892106da12f4050893b0b623e7c0aa801306860ee409b45e38bc61c8c11489690e86073a4b4cccf1fd2264c61684f101a2031c6898bd718e6129c7a08f7509851c8e114823104561c8c1b681cf1c7e) (ReplayFast.packedGroup 6 0x2ac76a851d1b1e38046b4859b075e19ac14682f504061bae17281ce86d329842b58b41096a00d475882290496025c369870d0e8e38f41148b29161e1bac28185d5058e0b141b485949d633ac476aca610ad62d0425a80351daa025c369870d0e8e38f476a82c7058a2ca458786eb0a06166c1b4c65b07860da276ac231046e2c023a1c03507ae023c16582c9150e2c3c02682370e852aee2568aba9683091453085d7096a15ac2cb8eaf0a062c7471e8b0e963b00d411b8b1d012d298625a83d7006a023c16582c900aa1ad43658fec896b12d45908b41006a0f5c04782cb05921ad453086cb1da92d0602a8b4094c300d41eb808f05960b2435a8a610d96090c77d8d69208f147458344b58ad6410c57a8a5f006a0f5c04782cb05860b2412285d70b2e166430d850f0cca17f48238a7f009a003c49e86db027212d2823c5d720892d0671e8b40a08b0354227504385960b1c0a08fb10d9635147fc4f77806a0b2c16286e31f613d46278867909b538f62ea8d7c9bdb0f1c14d4d7d886611225bec3a905192dbe2b58b638ce2166a5a5c5c70b512cee77d822d163b1b4c38686ea95fb15742bd85a895770f7c7914a61811e0b2c1648a609527035c2264a61801e1b6c6b349e18462412249ec2cb059200d47bb8fb08487090c55d82cb058e24f45b189e11f621b2c6a28a611ff22bf2530c93d16c60f5c1218abb006a023c16582c913c23ec436586b5009601545b7804d15261b3c373843308063ff41ef8a6105960b0c16284ad084613f407b80f108ba044424c847b0982184c7a849e18486051455d493d927a3714549493d84862aec014814516fa1ba43688dda8dd70b24162803303811b8e71e86ce8d8b278449e8fb088170f5c3d642439afa2cec121808f05960b241048a93009a00ac205904301522d8c02183d7163a1ad408a81f50d7e01ba205c24304122a4c015804d1afa2cec04782cb058e0b1409c8ded07ae102c5b180451ce2117407b840d022a1bac37186e915fa1d1c6a386c5029a02c40378b4b05260a441b34d7d8486023c10480d3152602946be80a7009a009c5b183d71bdb0b2c16486b50dc637b2821c045015137b609c8b7d85960b14208c11501e1090e047841116762df4549804d048608a416582c9058a00a404b86d30d961c3435a83d716c608fc58e81c10a062772121c24315752df62088b3b16fa08fc58e4b7d88222cec5be84111676090c55d803304520b241628ded0da61c3482181c09bdb104459d8243157600cc76a4b7d848a2df2208cded04922c7401b8ded04a22df41248b1d045209345a584111526410c16382c9058a070438586d50782051c1b350438a0614247138b628823023c16582c9009a00b46ef87050e121ad43cc83d708222d8c6bf85030b96160a6f6c229011e2aec6f68a93009a410c3698dfca08700a4114870d1bbe2c741258b7d208a0f5c1f98b629bbf0b241628dde9bdb2aec1149043163a091c1258b4b16fa411c5b78ded16c600d44b486d30e8e412616382c5208305248204ded80b610cc201803f1ce2389c0e4848b1bd9411e1149043163a092c5be808f07b20154018904585960b247bb8968a087023c16582c90066410c5b783d900aa1d0a821c43300660b2416280970da61c340e085031c4e2d8c2848f9316f941061e083669e7308bc79c503f894e1302263c4ad02a2131a81ec241067a09f410f503b886a112281cc433080540de3de873ca06b008c110503384a20822818c0d11cf5388e21c8e22a05b013478c50278c323b62810c2550ad63aba807c4231c3b0f8470e4fe78dae3dfa7e2c64b0ce53eee21a83df1f5e3d327a5c13b1e953eb608a8f1b82763c6a7d3c43308993e5e037800903793c7604b8f1d0d9535de7888f1888cf0f742118e3708cd17462b885d11aed3e3e28183f09e6f15ac1104f2788d63c7a791c4331add3b061218f969d3f101c7dd47599d3e14ec22446c98d921d62753c5db089d39360b28f229c1703447ff4df58902139a6f8c2811f4d35e630783531a79178e26885e28c4b18946eb4d6383be168c6dc4d3d836e0b620ffc06d03fd34ee0ec81f89a63181c16c42e38642187c1714cad876e1a125b0cea71be92d7e218900e96b700d47c78dbd1ebd1f1669e81c08e873ddc04b405380a2014c38044e981ba03da220c3270c320b8a061c42b1a6102f636a86d081671b0c03740858ce21662041c7e1004901765ae8b6100ba2f7c0428c7b00b238d40658d3b01660ed404140b3816630d402e8bdf010a31ec0658d3b04ce176c67a83c70b86009c01f8cd7028a08b414d8d79013502ce02e8bdf010a31ec21c8b5d16c200f406140858156176c67a83c7010a347c0b284f1088230d40598cad027a064c7f386fa816702ac0428d1f02ca110461a84f109d21d0c27480ab010a347c0b28441186a13c405e85db19ea0f1c19f87c501661b7437f814503251f161338271044615c469147438bb633d41e38d09079e08c44ce44e98156021468f8165088230d42ed8cf5078e170c1148fc104e2409a220c5db19ea0f1c02e8bdf007a034405180a50b6e22c4142c14f02e502162ed8cf5078e01745ef85c30f8a0214691843104e202cc29686d904521b346ed8c35041303447e24085886a176c67a805d17be2d745b08571088230d40428229045a08c466b8d090346)) (q (ReplayFast.packedGroup 6 0x417e21c905d819a176c226505b8bb61dfc8058f07009e35f462c50598836112282bc473132d06fe77980950a061b3c0e786c30dce06fa6bac1a3043e0e9c7ce8503039e0dcc6ba4f118856015478880b0a0ab19841e28370a0a7041408e5051859e0b441134feb8cc23faa827c5090b052dbe5b786d2a09b19a43378e770bfa119423d8e8b08b60064201504b8a661402746c2051d1941262ae85c50b0101c60268070a08f08ec11e8c54a08708fc15f5041894e2762803c5c50aba3fb63308de49fd717147004b1d8b8a2c727b6c0351ed93f6e25b81369c0f148430f81ce8ba3381c6c3443d887a14d42e84fd98a12161a7e9c4c11b6311b46d84ebd827a05745684369806a1304262845d02720da2729c6290c56169a6f9c4ad02a213126a7c0590196353a3d6c2271c3e394a3c1c141041e3af235bc2d506cd1ad62038df283bb013c01a808d07ae050406e8ef3012a1eb430686cb0eb61ad480381dd09ea1adc3c1850a8e4704f43918fa49f971e7c207826e9f8713c41e38196832b13c41e3819495eb172c6f645e18bc20b622b1c4a115e9127e2b1849f0e053ece25681369f4b04f47974f9783020a6a7bbc61b0a5135ee6bd8968894b037c06e84a49e2f08b466e4f138aea0882781c3210619353e01f8d4e841f10b41074edd8cb61174264443f887e1012311c62305c9395631784969adb08e4017811505ae051c72a8d6c9d3336042c34e55801603c2717c15d1c5e3d2a714c55d08521c0a20ac55d085210523d9c1570f651d8e1d68684894b12943b14e1788f217f23a5cd170e96343a093c157024d1ac61e386790d6138062ae85849bd3010c1248de88ef713cc3bd852e9bbf1e443e04119888a18c4319828b023111d62ae85c708e9375604884a11dc2135a6dec39103a51f1e01f87c696df13b42c44475807614241178e0082030b3416881d281b7156c2c2405781b6015c089847502012c861198e54963b15747004b138536055c7144b07803e0732580c2d706cd2bd609d8e988e931d243cf4af182a609347814aed8d863e5a568c3c709e2064a560c1a315812b2e25381530985075e10181d68e1f00ec2848f390e1e06f2560c33f048e087a53fc6f11e951bbe08a8f4b0276037437744d782ba128426b4a69812212843b486f91e95297e52f829e829b093419f814d1f96385c0544a5f9ba21c7a52ec679145d083e048820e93c314241178582927b054409945d7878e0a7a2cbc5a90ece1e522a8c527098619bc73b4527898a3f4c2644517878a064a263c04b1dba392225ac4210b310da604d8dbd07d10b2612c8084858710a47d9420f89421c0a0dfc2d5025304547bf800701e1048e16982cf026902ee05d8229006a048c04b86d30e8e0da409482c7058a093c8208ad0825302ec1148035012e1b4c091824f0e8e04a2091c0bb049e06fc0a48122837f091459041298252092c1074129817608a401a80970da61c346ef81291c4629fa091c0bb045200d404b86d30e8e0b1c162856b048a2c841b7865b163a17542ca40bb81760da40918acb05960b1401a812915a219c40df8ac1027a025436586cf1a8a1b9c2cb80f6837f0da409180bb159604a456886710592175a094c0350aa102f604d80bd06cd048e01a8123037e04a40a280950da61d1c25a4129837e048c21c8035028a0254369874713c200d404a86cb1a8a0b2c16182c714be15ac2cd86650cd63874211849b095a04a457a41bf824602ec01a8b210292025436987470ad62c740df44b58a0612d44f09046841f278458341bf858e0b142cd865b041d048e21c80bb006a2dbc2818671037e12d416481230a4e145c26380950d961b3c6a2875307de11742cb86710586297473b84c08b2f117416582c70252126c26044c78a0619c425a82c9024604f428b85270586297473b8d691ade0d041f08a68824700d4576813d024602540ae86cf16261d4c2538dd507dd0b262818671006a131c22e8f1707dd06fe338850316020b24162803507ae02342cb8af1027a048c04a893d1de6055c3698e350e1a29dc03581be9c47032c7114ed38c46375a25bc4b71da5165e263845d0b2d2c762818b21163a2c0628e8b00958b089475682208baf15ac2cd4597828a3dda2a8c23113c202f404b40bb8bae02ec1b4855115a215ac2cb8503163a147456245518bae15ac042436b802e008c0e6412385960b1c01a813d0e46048a16dc2db039d0b063198550841f0f141b540bb8ad609fc110801b0bae033405d82bf05820eac1078f1307993e760a28ef29e4705040914e87885a3a1a064c43901913c4e2b5827f0b32088c1bc82c09c7f10bc71f436186c23faa37ac1410de91ede2e387b69bbf00b46ef4e9f88563a7a77dc6030c4d3abe0148a02881b00ac20644f7846a3f6212ac2551d5d0f6e1ed84f6833f0b240cf46b785921ada76ac3ab200534c618a8d309d6f10ac7e1499b848e266a505c0d114153ac618a8fa49cfb12bc7894e019cfa0faa6fcc4431bf10b8e1c482e29ad315ac7004b41808a39c2280c5730a012cee1928fda9653187c7ce4ae584862b92587c41b0b310da61b48a61849e15ac5304a6985862bb452e8eb694c319c43a1c5d50b3112d601a8b3a86d312d4821803507ae023c16582c914c20da458782290496025c3a186cb07be1ad40268a69095a3c8a587c56b1682) (ReplayFast.packedGroup 6 0x34340a7903117aa15be203811508de3c2a140c46d01c234342568b4516860a042118021002e15bc615814f0152131409a858d1bb115be7478bd50257112c06a8ceb025627d468a428188da11945a28b431de215bc68a841f01c23434256844908ee176c675812b1856053c7e284c482573a3c6ed8bd50d96032c6a387c318e103862568b4516860f7c219842301c204e40a78c2b006235f44d482811a0e3ec436986cf0e4a1d4c47084c108ba11b47158ef11a2a344c7af8ccd0bb633ac11a8af504ce09c463880610182068c09587ac91c3170c2ad865b0b16344c6f082350bb633aa140cd7d08d63e52070cb43168a12b414080e102690a0621983df095a108c00c80e511c1038621980e107be12b4211908b0502101427e84c308ae3d4a140c01900c20a02845c0e1124e100c00c828185022432070c06301c2100c087890ca1130f7c219864b1f2619ca78bc2351e2d39461238e509faf00cc04b437786ee08926decdbd03a10ede2dc83b70d0113de27b8fd6a103420402e50878d121a4c50e5085854a0ca477a5083986201545fb5081847608d465f4eb5806a3ad41f7507f80ba30741178c10a03f407c0584faf87be053c25689a908463ebc470cf5309fa101245ac4f10cf222d448988e0a0fb032c7df507b822a393279dc5c70a59247e0088f3a923705ac2754911814a0054562436182b63d720fec2d91f0a07f21adc91106c20d6c48d834d12390d6e1ad8353123d1c46388907b14361a64529507b8d2e1abc51947118d561aa43488a1e8c8b00fc388808688b3191419c410d88b204340735079818e359283bc3ad074e196221fc061087d34de37881248dcb11143728d36a0eb14740e7502f85a20b4c1ef902ea0e70bf417d9070a0db099c138906ca0e315ac14690508a47011c29181d4a0df0b441678ee2a0db0b441678dff16fd2a7654c815b15393ede11488ea9203093c475c2d1059e3eda46bc24903070bf417d82d1059e087c1128571051905ee46b818302f6249246bc90102fe23aa462c2cf059a22fc462835711ad41ae54a81f5163d3da67b48b209f730b441678fb8916f22dc0da88be9bc70f740228de2a0d30b3c1698fb2a0cf0b3c1698afb1b962dd2832c2410449070601b81c0807b00f4750506185a20b3c8304a9d82ae0b3c1698a99153a059409b84b31565418e16882cf048a3eda6acc2d1059a356282dcd410b0d3a8616882d307be3a82820c14f2081016602c89eca0870544820c4ad024540f616782cd207a41044fe834b13d5410616782cd06a20d7c4eb503d859e0b344ef89f306ae2872772c5191dc93cbe17a83010799003609e8d45041e00347975039821e1f3a807c23d0b0d402e32d8de49fd308f47f547618ec21cd221ec241087926a623d89a885bb0b7429081ce9fcb14647f24f878aea3e1a4d4c0e513513ef60b580c09f3b106c23c8f869cfb039473e4d9982ba3d2c2508d988e93051c16b82390cc21d227b1c0131cf93c8e2218f349d6f40fc73e81a09d4f05746ee4e8f880e3dca1edc19d07b53a36203804f1ae63a3c7bf4d6d848238b23a4d0550e9216223aacd730eaa1ba42848d6c887b12b40a8843c85d3187c17444d789ae3d2a4f6c3dd0082378a3bec2d713d9135e26b86f98df21df2741c829036a20ca740c5f30ce536a601b814705ae03c20e0c2d703813696018803718211f160a582d70f8a026a54fc41b1d210c3654f8a9d06193666378877509b135d62168a689a5b104c26c4b8185c202222c6c6650cd616348074afd96fe2e0418643999b320e62539c0dd1e4519a63388df2834319a40d04a6f84820882521c4a71bf527267b18134840b081401f81a31b4a3a32362c6eb0d961d3c36249a988ca116a4d3c05b2071261633c8a3c8187030c78a85031f39030e0df80c2887b0cfc7f440c3818626144d38ddb0d96351c2ed8d7d20762f9421e8be8934f402c4c2c0c317463c1c0278c811257176c6be447d88fa116a394ce8315891bae21a90408d7309142cc45bf886a3e4a263c6791309121621884a102d23ef221ec1651eb90af61d685be85030ec40bc427f8c6618bc2ab427b859a0b440e640c3818606fe06a8ea68187030c0df80cd040e176c13f90428427054410942759aa2168c75b41bf837e030c10385db006a08fc0a2809b0d9e1d4c1f585031c9209ea0dfc1bf018608a42ed82071aea0af2139c373079906fe06182070bb637c413381bf006a051404a8ef30da61b2c3d38d4704e62e946a88d7d17cd09ce2818449084a3a0457e40c3a0be09cc0df8035028a026c36586cf0ea635cc5cc85db050209d421b843d0ae2030c5de4281837e00d404d86cf0ea635cc36984ed05023fac5dc42818bb609042e289a684eb1dfc5e14273837e00d4114823b047a29cc5378bb91732176c0a280951de61b4c365857b0afe1e9c6a382811256290c1c182230ae22f0c2188f791256290c4e48395071e09cc13a89e7141234b418787288503099c1408bc30aba10c42d48d51016214ac5de804b058310cc20241bfa0b606fc2ed8035012e1b3c36186b90a0608fc263827b8a06081c11f81cf059a068c6f882c10aa615644d38619064e15e437589a9207a36a41be82bd044a09ec20d85730aea0c3469a85fd090a100a781c2cd1e0541861408dfe837f416c1038229006a05140df505ba0b6)))) (q (q (ReplayFast.packedGroup 6 0x1d603a8dc50ee901d604980d700ea339c04985151b66032228ac43900ea339c0498b25164611ac1f9812b07e2325c4e6815d095612a46ee8515168101d65e2809301ae01d42038ce91afa27d42e185d519de00642ae87791e9e03223bcccef087e14ac33c842d138d1dd667380cb0687318401a8b251646100c6748f0f00aa325c2568ddb0d96351c7ae8d511e32055c13380c9043640ec21a85c309ce11e42df89f5003233bc2ae8343026e007c3d6821f08da08a4805903e8877101c3754403964a2c8c4c984030eea18e2201cc610866032421d8bc51426306c68a80191402100c677443b9afa170c6308433009a173c21d8cee8eeb10cc6d14403886611242e1843107be016c7fe8f551426100c29580c9183611cc0b2867909e210ec26d80070eea1de437887a71f4a169c64b855b1cd134fe2ea844e88cf00d478e412980ea306c01783e51ab203240948ce908ce40546304467884e119a094c07518360f946ac80c9005e04a4630840b885e119a094c0c7132501d67b98ce9005e3c1c0a281151bb6012c003840b1de61b2c3678d7d1e9a11742818d450d861b9c2e180c900ea04a47d281ef05aa06d464b8cbd095a073c67684c11a7e08a42ad865b1bca00626accce71ab233a421a8b2516463d3c6d1cfaf00c535662038da319ce35646d18ce7012636ce2538435025627326d1c04f1d1e3dfc60d86bf0dd631846afc0c71ffd1b1625386c49ab33cf460d4d3f8d9634fc63084391e5134fe6a28d4702ca3c647ae800719d23e941ef84331dce325a68bc4ad19d934560648ffd0a563ea4677842d0b8a157433c89c78b4e3c243d149bd937a271c34d89ca9a2705940704d0f8ca219fa500c5cd089111fe16b800482ef07841464063894e11fc7a68db31402018c0bb41c38ad6088a0ddc02d00dd00160e180050375195e32b8ac493d727ac1a58a1c9a1317942f8852899db0f7c2198422999f0c0417982148f7f04f43df86cb1d4533360208e70994b11b481f4ca3803e04da639c3dd1ec20fd2616c3ab02f12f5e34c8a54969310e42244b47868a1eb25a0c0191fa213dc60d492380821ede02d808682c31a54843405782c2015a377c02b0ddd189621887b688b3011c6ac43a38746116216ec20b05b906660488198835f00dc0d741a5820206921aac0131cbd09be2108f52803309bc00c8ced019a10e422680190bb633b200cc26f0c4a3efc0658bd7185a051421c89f51a2e0a3c1e783550f9a03247a784a71a1e10a4027801909d613940b58473139a34244918fb0939b0554709401984de3d3c68784a7087200643288edf1d1e342200cc26f1e9e343c0278d170852129c5a48b470d0205bc6fc83b31ee200640088473026e0fd46528d091d46248e2038e970d951f3626584f10cf2219450f867f09561d2e32884228c4b40541374363939a32b4527426f98e60d8c616862519da248c064816504de05143a587cd0da11d2e1f98fb11a1109be6768ccf0e961b64366826e8e9705942178f191eba3d64025874a92473ffc1b18c2d18e61894676863901ae343c0a289230d96351c3e189f51a2d248e7d88dc51a11189631280c90eb310d41ac462586c630b463981bf17ae00a40268f190db21b34815443b89e23e621b1cc7306c6343c3128bd701a239ec09c843b01921d6467681651eba1b743e6c6ff15a11d666518625887603242158f3d1a1200bc203846782ca39aa21dcb49168e10d47ff80d117ae10ec6848b4108ba103465284b308cd10ee7ff80d117ae101c7ff80d117ae034c676805513ea345c7f387c286c731cc5098bd71e7a34246388ced199a03247a6847f087635f4008801b06c6248c68b862502221f32312ce850db61b0c6be847f005e013421987590a82125c2a1862500de074c0fa8cce86c710ec2a08362999b31cc5098bd7009a10cc78c86d90de22d245a38faf199902ce0fa802904de34fc36780090165343630f893b1c0d341e6cf8fb099d7351c1b04ccd9e963292651c0cf17ad31c62ed80d3089d30ae1ec8e2897ab143c7724b4584a2166a5a1c0d1089923861248208900315747e34045808a357a3d5c1a30e5103862188f588193038465180c918e2056c0b9813b168630ac0aa880100620384651815b02761eac787849b1a1a13142198d7d11c2108a5a1c0e11946056c79e8d07168610cc6868b4517aa034422785db079e33ac1e388b0968b101c7a04b4381c2328c0ad813b089603440698bd519d6013408a89f51a2a359c1e389a99cae1b72064c0c9202a30aa064c0e1012605546ed80e1194604ec06e86d30d9e13b437389a91a0e2d1422e8b43019203345ea89931d1e34325a2c031087203cc08a844b01962f525a1cceb0da613b44d48d070d9635140708ca30276130c24d8ecf02ae38d45ea8e8f1a1a35f421f853b079e0f1c49049a9887211ac1f9844908960fc426485c30b1e0334281865b1a2613dc2c4458d81a23dd2070c4ad01c2341c23583f31e7a0fc42608ccd1856140c32d812b086e345478f8d130503157411d905b1f2104ae256846b09820fc430d83dd0892192c6d140e181c23434140895918563a3c5ea812b05020384686895918563a3c5ea8439086e31c468a89a91bb50a060708d0d08ba0a0421c843718e234542c68c2b028a3a3c7d88bd513531b2c6a387c3037e33aa2c6c03901c2) (q (ReplayFast.packedGroup 6 0x3f2c59d407f8b9e0bf42fc85390baa14ec295804b05f60a342e1807f007a2c94713809f13022ada04fc5cf0b860b44167809f157a2c7c5b289830a121b4c2768ef90b05027e13884310aba16a43d186cd1ba2260c5508f39155901fe2e785d50a7614ac02582fd05f60a342e180ad152a2a3c13884310aba01fc2d4809f0f46298c6e889c91afe29c479c8a82815b0bec2e785d500960bf42e182f105fe02b457e831d157a0bf417d828d05a20b3c0c182270ab60f1c18a431d85f6175417f82fd05e22bf42fa86810a7615044e48d7f20d62c7c5b2850912f902b613880ad1bd9022657185f50bd60bec178818311ae093456383cb0ce62b4c0fa89cc80f7022403d810185e20bfc08e409f8aba1f04080408980f60bec2fa85cf00960bf414685c30bd60bc416882cf059a17540448183044e156c04f827120da0f1c18a8abd0f5e093483583cb0ce62d343308974862b2a540148de5012e19843698b4d0e4a091c835829e813f0b3c16882fd05f6173c14682270ab6060c2ea804b0b86027c54a8a8f00fe09341238a63020329c40198de51fae1b4c39287a705361a3c312407f951e17d42f582fb05e22a041e5867300fd027e17d85f50b9e1a042e180ad05360eec04f40ad809a0bec2fa86810e3a351c74280ad0162055c217821b16ed022617d82f107a2173c0448433080a004408082fd05f60a3416882cf08ee089a080c5cf0baa299c17d85f50d02012c0c18101158e07d418a824d01ad0c5616782cd04ca2b4c05083c307a5040608082470a8e0c5204fc9bd013e01b447f88fb0d3623f204fc96512ba1a6c4af40898b9e0bec17e828d05fe019c82882d105a6404c0c18477013e035a03dc04b05fa0bec2e7828d0b860b44167807b063a17540c182270b222b9c5718ac70c0202240688a991fae1b4c2768b3b13fe354a300c2d105a611dc03c807d2025164621085911ffa09c416782d30c0203843e18157026e056c57c46018dbe1c946f645919ffa2c7c5b883c70b22034455e826500663c3c8218afe8b2317e42f582cd011222dc46a88cd11a60fe429488cf0082122c738431d85f60bc41e8407b80d2012c2e7803f164a09ec2c8807b03560bf417d828d0bea17ac17882cf059a151c1e58673063a18044ae89b1136e27044e183110c162322300c2cf059a180418b88bd136a26ec4e989d10696181c46048bd862e0b3c16686a1139e26e44d981db06a2182c0fe460192c21a844b1431d863a0a4c4628b4d04e22b4a18ec2fb0bea1a0416782cd117a28cc4f28a3513f228a44bb831d0c0223261ab88c183b607f245ec8c1117a076416782cd0d12278c4fb83110c160d5c0fe48c192e61a244ba407b809600fc123827a8097173c2a185c30bea17ac17e82fb05e20bfc2a4854d0baa1a0403d804b15fa2cf43e083cb0ce62d341e18661146a22f60b08a308f83091c0c1407f878619844e1404b8b86173c2a185490a9a175403d820d07e60b3403f8433080a3eac0258b2714f200bc1238b370aba170c59186611bca235c552404b8b86173c2a185490a9a175403d82cd00fe10cc2028fab00960bec2fa868103de0bc40e2824707960c5657185f50bd619cc56983c30cc240f451a8693146107161388431203d01fe2e185cf0a8615242a685d500f6083417e82fb051a0bfc03382d1059e0b4c0c181c5044d01ee17d82fd051a0bc416882d3042a0c5403f807b2026414218ac2fd05e208547fe8e2705f617d434081ef051a0bfc16782cd11c622f457e8b1f16ca142446488c111ca239c4ec83150c0e1f041d148bd917a2d045e28509158e259c5884bc595ae259c5a84b4195c6259c5b548e3967a2c0c5938b370a1222f647188bd0b4a239a35ac7cb1cde1ad259dcac71e722b5a592c03f0201288e58481f5150125ae5818509164d259e02a842b04e2407a462c2cf059a25ac16782cd06a20d7c4b348c38bea17ac17d82f1059e0b341e586731646198446188c493ff140c713498392d23f5c01a8b0a930341b41e38fc102ae056c0b2906692fb26044be8693130527be837818293b317d42f582fb05e20b3c16683490cc20f2c3398a2313de0d2c4ff49cd8cc20f0c4ba49c980860402465cad708b22b1a461c8c30696232a271cd511655043e27183b9021e1a0c2f98486938f0c141e847c1a06e189a3bcc0351b920fba32cc6591c391dd61d482a707a11dae1d482a907a10e7e18e862686730e7c19c45df8152035a231c7c10f761e143b5850d0bbe118a2e0c30107a1168e034811c8397072c1c3838909922cec1c3838906e613142108e50864b0c9408e4557882e170228ac3250c320b92170c01f044d0afe25684c08397072c1e74205875605d20e5c1cb05520acc28a8e1b05c1072e1708dd70c32072c19282b1040a04720e5c2070ab2155c0e582bf075218cc0f48f02825f27240974515874e400a1fdc3fb046608d461344038b461dea1a1c32f06da02047d1412993b21afa03ac77519ce01d47df81290686306a094c075089610dc677851519d204a45e28403003215747ff80c9084e0f647ba8a69192d04a63ba8ce70a2a33a420381288eeb37145e2846b00ea3cf41f983f1183632f47ff844f1f7e03242258c61083240b426086d90b1e1b347c880188a2b01d44c944039a7e01d603a8c1b01a2031c5e28f3d19ce04a4203840319d1) (ReplayFast.packedGroup 6 0x2b3402a80588113009c065844e80cf022456684390d9a00f4114806681131b34020803d04520bf417d82d1059e02ac14682270836019e7eb8aa5008e009c5a1405988560b3c1698f19015e0d840444041808e029c02c8acd0082019c5528033007a08a416882cf012e1b2c6a38dff1d42099c27140a780ce2a945938033008e00f41148027059e0b4c21b844d0196025c56686cb1a8e3ea459580551e1e3d74233808995e6055c6e58b3080cf011c01384371685011e17e81ab05e2085453c803d004e17e40338089008e35f44fa85388113009c5938d7d0bea0bec2df807b0d0e2cf459880270bf20bf41788b2b0a72101c2a985930cf2292452286a507a2283203dc4371401019e01390050356009c17e82fb00ce01ec146905108362a4a03dc0271691019e013907905fa0bc410a80270bf217ac17f806b0a72019c2a98de30a5101ae0138d7c807b23ac01e40478a36154a01ecb370356009c17e82f105a20bfc16782d30306087c11284390842011c01e8aa5011a00cc03d8b2700b229e410a844d0172025c09b86cb0d9e2bcc373813d023a045406e88f911e61fc403581ae80f72cdc02389ef167a06ac01385f90bd60f9428485290b8a26ba01ec1830872009c01e4047830610e4013823b154a00f6063844c804f00f411485db004e01ec59b8047160608ec11c8aa5011201d2023c5db004e00f411482d1059a011c59381dd039e07541068543014d07762ed8027008e2c9c01e822905a20b342a4853b039a00fc053c04314f22a940c1843f1d1e2caa023c03d04520b441668522804f00f411488eb008e009c2ed803d0452029c117823315422c24044c183007a08a404440a7808e009c2ed803d04522c6455b822b0032060c044c0c702a6029a023c027007a08d41168fb71631009e01e822911d602240d585db007a08a41668027046a08c454780190b9e0fcc0c18b7f00ba011c0e7853b087e2dac821840703ba2bea023c3f300ba00f411485db0306150c21f8e8f16d5009e04485db007a08a416882ff059a07c40f785490a8615340ea80270086011c5318aad030610fc558804f080e09ec1f4845d1f7e0db424c427b8d92298a0f8c0890bb600f411485c305a20b3c16681cd039e116401380430a06151c29d8aad156e298c4f78183043e089455e843f04ce156c5588429080e0fac3ab84ed0f4e160473f86890d1a28ea044c03d045200fc106827a80f73edc01ec5db0079012e1338226807b175404483bb16d6012c03d8ab7007a170c1e387cb0da61c9414d82670e8a2a3c74781f116ba0fcc58c43bb809601ec0448ab7007a170c8178027078e025c36986d10e4a1bfc14d82670e8a1f3c5478157028a383a18ac6d30f95022617882fb07a202242e7807b009600f42e1843905a20b3c16683c70f961b4c36784ed0e4a1b9c57a829f04ce07bc3a29051043e156c21083150b0a160c1dd8fe90cb6140c01481f107a6091c71c8011098a1f3471080c887a7288c82184c115de11747d643bb878e0b4416784ed0e4a20047f48d5315ea0a7c32d82670e8a414410f8a81084213142609043048e04e422e8a6b14e2026401981b501ba1b8a044c07b05f617d42e7868101120eec7df803c8777099c2e78abd0aba012c01e84390b8602e457a83bb0e3a1d9c74384a71565022603d85cf05f617d4340804b007a17ac17882d105fe0b3c3a2821f14c602241e883c707a62ac421f85410a8636340fa8aa1048e2aac339811d0cc2045448143d394c62af417d85f50d0217e417e83f70a720f4c2d28a07142e101c3498aad144e151c4ee43d394c60bc417f8a0d080e2ab44ee846b0a8e047424c43bb85fa0bec17882ff059e0b4c09b84eb061a2acc18ec15d028319e427889548113173c55e855d05f617d4340804b0b860bc41e883c715ea27144df871f0d1a1e5a03dd0150079012e2e7803d00f6012c80a8aa480f72cf42ae807a809700f42e1804b011205042c1807a828301647b68b268113012c2e18a790baa3dbc59b404b809601ee2ea8b36809700f402580591a9e25aa025c5030b8629e4014804b00f62c0c28489dd164d01ee16681cf1fda091c03a404b94f200f417e82f103de150c10a843f1cda2cac35a8b26807b173c17e82fb05a20b3c169828d009600f459e8acd086201ec0448a79009a0c741dd8aa51bfa1b2c6a380af02ae089c210813702810eee2818b3713922c0c2848d7f164d0c7601e85c3159a01ec59b85cf167a15740448a791ede2a942188183049a2c8c33085890f2a351c4618acd05f60bfc16782d3014204bc0a0cf3f15e5022616782d105fa0bec2e7828d044e106c0c1803d167a01ec59b855d0096170c0448b2708b2389c2818b371c822a94132879d208605045794089966e022459b8b3d0aba0b4416685830f3e103c18e8b030f5e0a24552431d966e160c3cf840f07ca17e42f581ab0a52276403a8a0b0f962a92056c2d31426016c3da8aa513da2c0c5938509013f05143ce40898a0614245928b0280f7173c839403d807a01ea03fcdfd1a82354a01ec04b05fa0bec2e785c30bf217d429c85410a761754340807f15ce2b8c01e8a6701122b9c2ae82d1059a2a640148dfd1bca1b4c36586610e4a2b4c8218ac3013e2b1c46581d307ae00441078f4d15bd027e0fa81f10d1e1a844c3403d807a2c947138a99158e))) (q (q (ReplayFast.packedGroup 6 0x22aa2bec6a30d3e22922bdc84d0d36215a2a2c5450d321aac456454590e21a44436450b80da1ff226cc4d910de1a7443644d98d561a9445544918d56224a150c329054109d66a3875b04e9119e02a84668807187c0e940bf803a105c15182b5017d0e861c18224873703bc43143539e66218a1a6c34d105a0d4c425434d869a0d2c4144365873620ac1b2885c87370d4c1ab88388717005c052838b01450e1e00581b88673107c12c86d685ef352474242ed85ee3732170c4a707ba11c423486bc855717a4740427b8c5e12420e2c2e1026900062e38235038a09c40008d7a847f13cc3c7873705da36e2108c6491ce5072e19482b91b3905fe2598443123503fe0bf80ff120a0e6c1c58385039505fe0bf80ff120a0cb44d5821104f615342a58545148a28fc52082a11396358c11f878d14921cac1c4837913d227ec1898d7885430ea415283d0847f18242bd81df1ac6100c3c681b70e7627a46c9823e84f7237407f890512f60c6c196817f042226ac3ba89cb04f6292413b89e9070e24b40c48a3c84ef182c0d8827705b109ee1c783890397072c49642779f0a1d2a11fc37313f508461e78277079905fe1a4817f065a0d241e683a713f60d4c1cd89aa839703ac4f4417fa04e27a207fca3d01fe27a413d81cb125a04140bf895081ff123c51e8a3701de24b411f838f091a3b548018db7079e28e44a883a9074e084431680ff0bc6272c4fd897b0ede076418883a0847f0cb4524823f062225ec46e82b71b9a0db211fc23f147e151c52286a3147908fe51b8611054225ec26c854d0a8a29145208579047e06ac0db89ab05560d0c46e423f85b208fc69742a18c220cb40da857d00d20ce40ec81db13962904150854105b2291439686bb0af21e143e4850b0bba198a2bec611065a123408e8a39020a28f46db89510692178c16c86bb0edd0ce60da81fd06920d941ab89ab13f60e9c19c8e1889b30d241b28357135627ec15583a71c310f2677084d881ff03ec07f8905091a28e21cdcffb11b90ce615888dc84ef09dc4bd82b711b909de1d483a7073609dc15d88dc84ef272c0ec89ab13f60a3c52282770cb6364c2be869d0e7e0064523871b0b3a14f46998a4084ef29144d589cb13f60a3c52481c3003217142bd8277147e1c5c30d873b0ce618fc19c42a187520d241b283c9054226aa3a5c2911a751b9625384c48d071d2c7cf467d863e3bea270cf2b0181137e03688e485a73fec12683ad05760f4419484e11aaa137c1698d890ec619442dc85b10dca007400b808701ad137e15d83ad1ff60e2c1c68d5507a20cb426284df092d138647183ad05760f4417b8ffb071a0e2c1ba867d09c21a0a46ac14511a9239630781b503f9235609d8c048cfb16e4329867d11a9238e7fd838d07161d8c270c4e1098923560ba8135003e37fa469c32d1b39233e01989d48d7b12c4723439d873a076418b86bc91971264249863b1c2d2326742827108623d0a462c1c912d9085e243821709d5230e31a8e549183106422540639e9e018a45ec03512d1077622e81dc917319e445c45518a4e154423281a0916f15ac1278084916718d431984008fe338dc0d04745849e15ac6b7874516c51f364b48d491acd1f0674489dc816708b405947af94a629543508a1e8f2f0bdc17981788ed3053c06381728e8b12a420c8bd486ef0ddc05446e387920e9c1d482268daf199c2cc46c986f6089235ac3e710c1199e333866d1c3910160fa802d08091a1e3258e028d0313c424245899f76018a062c0cf018a3232067c14f1d81031606280cf177103160628c55027603742c480c901a63ffa30cc55d1ae9181e22e8f8e8c0308d46a987950f3e351c2078d67000225a22fcc22f00e90f4e11781f507a517ae39485988b4b10d4211459187160f322c4c74d1fdd158e0ea820b1d7d148e7f7816909423a6a28acd370db10d062ba83411ca112be21a84af0845138e27189350d3624ba271c6950d5a24c222cc61f05c9113621782710cf216b2214c2511e6d10160268fcd0dae359a1e9c5c720450eee0768004861b176402c42d3875a398a168c60b06be0b62156c619064e0b9a13dc3870a2908fe3c2872c843f176c7d341f182a628920eec5030ef1073e20380c28307101c4c84067807a009c02c818300ce00f417d82ff011210d4219817920c62dac5718b75080e059406188b301a62ada0c1c067015a00f48318a8e80cf019c01382d1059e01ae7ab844880cf00f405385f90bd615dc033823f0a51019e01e8067055a01ac01382fd0bf2154c8308538825f15742188768815b02b401e410180aa35da053c03d014e02b60139044814f040401385fb05fe11242358217092502260138448808b011401382fd05f60bc417f8059153240ec559806701aa298c0bc902d153a41a436c830d0de2158a033c027089d01660668d64808f19e46cc40418272384a01ec2fd05f60b44167803d083610e421b828d044d00f601e8027089900f60238a79007a2c0c01f8ea11656010459382fb05fe0b3c16980d101962a9456680351e1e01545798059025e1b6409c8eaa808f01045938027008e2a947478d7d1655011e01e8b0311ae00f480d8b02808300f41f98b02807b010402382fd05f600f459b8e2320e100f6020804700ce2cf401e82290aba1714056406780ce1b6459580470112) (ReplayFast.packedGroup 6 0x24415680910096100c3c781fb0392187c6d380be83f7107c01186c883931a840254091809602443508091009607240fc8491112107e635786ad114907260258091017e173c7d0841f004636441d98226817f02fc44b8695112502fe356869b11590246025878f012202fc0d882110402153440f869b104d06c631783e307c2105c04481a0817f02443098403017e140c025878f07ba06d42fa8b0b0ce60e5c0d841b58c2618bc1f183dd07c2068470e82110c9e15ec0da8cc90696216c34d885e812302fc025809110aa0c3c30781c9104a06d441b85411146076c279850d0f121aec38a82d9078607e20e4c80f0095024605f804b08061e3c1ee86a703920a6c02e857f0cc2213430483dd07aa0f7c0da8cd319920b440a881530e5a323c6d28c110f0a1c4c1e3809101ba026c28681fb0d9613d47f8429b8d4e1a9444841c980961a9c352889100961a9c2a6881e817f012c3c780bf07c60f740d98f77036f2234356889a83670f8c1f0862f0c2a2234357869b11320ea444f40bf809602fc44e86a7111902fe3c7841d07c60f7405f852880971e3c20e83e307ba072402585290c3602fe31084c08097072420180a50f1e0f8c1f088670366009c025886f097e2194431860d053620642a1854d10d221b434988710c623e840d0883d017e077c4258eb10f72118c3c581b71b7220b42cf82af1b2236ac1328e0b199d0a6e0528867009621bc3c783dd0366017401381c908060f8c1f0829b072e0e440d081b116190a6e0528403009621bc25f88630c1a21940e480bf109606d414d882b10d90a6e1ee81c9014a012c437840310ca02fc42581b5199206cc3c7841f0046184c339864f10b20d3411382a31cba099205fc0a50f1e187c220867310da192434988708097029417580a50f1e0f740d9805d0cc20724201804b0a9a2062025c3dd00ba0f7c05f88eb0096334a05fc3dd199211040da884a80970f7402e857f105a170c20f802302a2054c1bf88eb1b4a323c60887cb1e1e1b4c62b8725017e32fc025829a8367072420180a50f1e0f74435868910de13642bc8cd70fa620640da81b3109620ec41647d3814a23ca344c41f07c6008c1f088650d2e1aa4438886d0c2608446ca87d28393100c011801703921a2440588dd072a0e5c0ea480b880607243448349014a219c3c783dd00ba0e44425860f1016238c4364391872a0e44437857f10591a26052868910de23e4175480b90ce06ac01180171096074c69885430e5a21a43c2880a91f31a2446e81c9083a008c00b84c10c2e3b642a681d28d13072420180a50f1e12fc43288630d1221ac34b86a910e20844436482b88c63ac2344c0a510ce18340d5878f0d1221b4349887108c6192475886730c3e212a344c023002e15341cfd02703a50726052878f03920e7c30d867310ca192443886970d2621ac2a3886c873f029441580a510de151c17541c98356100c05283490d120e5c1c881c910de212c40c860b06220b6439587bb11ba238c1cf886c91bb029441546898806029420f88f90d1223161bd8e508d1321bc20f8023002e07342a5886d09b21a2443888dd118923e620f83831ca123ce2a6882891d715fc0da882d0722212a471c023002e151c2a68dbc8d930e4436448dd883e008c1db8655044920ee1c884408c2b0f8c1ee8614902320442a38837914e1abc44a48118046005c40681d3101f2254357854d114d20361c890268c2b1854294480b89e614323e9c39704491b5e1f183dd0a52152c1b54403814a201c201880d0d5a2022201c0a5100e0e2c3c783e307c218bc40486af0d36202c40883a9804e0684108438b883a13121bbc023002e186c20142bd883e008c38d40a5814a0802154c41f082e0ea415e4201882e1122052c41f0046005c10080a505760f3c154837686eb20c440f8841109a09dc44a42a98402029415d824d079d08061c583dd083a008415483cf040216dc1ba838d026a2354407880d0d12204416987d284031b5c3b5832905f208043c7838b05520f3c01383dd0046005c471901d106e237441c868910760edc684855491bb0f8c1f081a08daf0e2c15483cf083a008446e85b706ea0e3409a87d305a6213a1c5c41f00460cb43b5838b056608821c5c32d0ed6107c01186d707a1029600b838b014a239e15983ce91c70f7420f8023002e16e472883732049237620f90348fa70f7446a87d28b73420483f42a98566107c01182a904410de620f8023044208943ba85b906f20cb4427c84f11ba225c344889491bb1a4c34f88ae909f22ac456868d11251f463ec87d101d61f4a2dac86f05d721b434f886484030f8c1ef85b51a6907ee10082eb03f506c674181b10366213a42ecef5044d20ae437882990d61a8c432463f90ea151c31f450b8a1621e23e4c7c9115e1a6c44a47c98d4e1a3c44b46a18d4222ac35688948f1f105c7c9476f91521a6c448474b8d5e1a6c4118fa1104d1cfe438869310c91cee1dc8d908e6f0f141e38ce68e5f0f2c38dc3790e2f0e3411246a18d421a9c44946e3883e008c37146d7874e089a34ec6310c923872168c30f05a1155e842872f0aad198e2a581cc8c7f218443b86a110f1178e2a288a9114a1a5443545dd883a123c260459d883e107419690770799136626c88a7114a1a84435457d8afa224c44a869d112115f62be88a70d52)) (q (ReplayFast.packedGroup 6 0x151c07740ff88ba03ec3ea82a5058e1fb407f87e700961a443f4854b01dd03fe2a480fe854b1f5407d841f00460a942a1871b0aad0a963ea845d05520a9419480fb083e008c39742a5883e105c15c82a50b7a14fc07f42e7803213dc7ea8d3885b30ebc6b441e183c2333c14640bf817e01b4437408780da021c45742a389a2222a13bc4a9054500de01b827685a310847c44273847a09ca166c02f13e10b2e1f084ae83f700c40fd42c7875a3642036c65b00d90ad600a8ec6855f00c43c142ad85961292151c5f31f3909de11b87c484e700c47f641ff84fe39d2015c02b082107ee11e900683f310b424f41d3827638ba0e4c3d9082906d6117870e81f71fac036c0fb00da15f40da82bb039106d60da806d0afa213c07d841f00460f3c0e983791e9208920e9c06d0393008c00b801d00421fa434f8082836b03ec036857d083a0acc2db84c48367107c01181238562088207fc04b01df1f8c3ee83e70fbd01b607d832d010e008c00b801d004201b40918d9d01de0adc0d940ef81f603fc30b848f065a021c03681231b3a18bc1d683cd00960a3c033833906920f8c1ef81c901de0e2c2c881b50dae154c2dd81d30d461fec4118847062609da0e9c7f906260dd20e4c3e107c6185c6ca841f00460e1411240ff883a1302052c0a510f903be42686a310a101b607d808700da03fc1968d9d05761f72036c0fb065a01b40e48547004e18bc07d80870096107c20e81b110ae185c0778658839303ec3b5841f00460eb46ce8a6f079901b607d832d0ed6151c043804b00da11741f381b110860eb46ce81cb079a0acc4108349039220ca036c0fb065a1dac2a38087009601b424781b1107e0eb46ce81cb079a0acc40e8349105e0726188827680db03ec196876b004e18bc04381c90a9a3874036859d0ffe1fd43f783491b3a0c4413b82b30fe507262a380270c5e012c1f185e50c2e06c44658d8880db0c4c07d832d0ed6151c013862f010e153470e85410b3a0d240e4806d113e210c6ce8277056620ca0e4c8271b3a0aec3ea406d862601b447281d903b6211207dc087017e012c1f183e110e203ec42581c910ca1a8c43585470a82074c43388690fee0c4c0fc83e710c6185c6ca854d10b220641ab81db09bd07e605f8860839302fc17540fb817e0bac05f81f91052012c2a380fb0392219a0fcc0bf10ca1a8c43580bf100e074c3fb818910c9074e2a388670096123c0e4c6b510c506d641886a3106906ce3f386a30105048e45486a3112d043e1d3832106e60f2a07ec3b7044103be19083a704e5021e0438675109d021e04380ef0d161a3444840ef914e1a5c44a40878a8e03bc44e86750096107400b801d082e0f7c43c83e7110615042a6848f091222544518825010e142c44484e5099e0fe45f140ef8a8e1a34446868d0cea18a420e8017003a105c1ef80ef10e621f424784890ff2153444384e50a82207c04380fd111e01b418d83f903b63a4c5438be30f2619ec39c40ef8d1a012c1f38872817f1a840778547017d03be077889501de2274025887907ce220c247818d0ff903ee30b810e81df0f8c1ef86a701de1a8407d88090f9202fc2dd83b70a8e223c2f28655111a153442d881f06a20c5c0ed88730246123c3fc806d11ca2134087c32705ca238c17340fb8d42043c07d41b190f6227c1f38884821f1a9c1ef87c9017e210408788870a9a02fc40f831703b20a4c2a08547111e2234439812307f2123c29887f90f261c540ff40fb8d421a9c05f8841102a153440f8293017e1f241f183e10a82223c439862b0246123c30b87f91b2a03ec036885b058e0e72091c04b017e21f42a380a587ce2232048c89907ce21fa025c0a50392012c3e481f8809706c40e480910c5e012c09c80a50f1e107c20e8023002e184c26181fb091e048c70e864f053615342a381d3044e03ac0d981b50e9503ae42580eb0fed0a6e0fe88710d2e21aa0fdc1b10122012c09c841d0986213424780eb0ff106c60d88091059a18bc1f183e10342409a0fcc87110de1a3443241c98362024420b861301121a720d8c04b01df04e41c540bf853620da051c0bf1ccd024605280910b6a1a84048c04b027202943c7841d07ba008404881b1059a187c07781350d3a15140fc86951152235409c83dd002e02a40518393039107e6166861f0d3a029439f41b78c6219240138e1c836302940d8884b014a012c09181b70e7d048e09c841d07ba048c09d8af6836f19243188e1d0c3a0e6a0d8c3e30d5a1aac0d880bf112218c432480271b6106c60258139083a130a048c04b014a024443640ef8c3e193c1be8672812302fc44986310c9207e40138e1d0c3a187c44080ef10a5012e1f183dd07c2012c04881b10d4202fc3188649036e224c0fc8027034238741bb82070e6d06de201804b012206c435080bf0c9218c425f81ab07c60f8418c86ad0d56224443e80270c0a06846d681b708c6189a0e4c2b50e6d06c60488023002e06c40e481fb0a8e0e7a0fdc1b100961e3c0fd821103fb1dbc3578699112d07ee0e480910356012c20180a50046005c15181fb03a6204429e86a50bba228442887fb104618fc0ed830f06be182c03681fc854706c481341c98a9a08020d8c0910806238c0258403036202440e481fb053620420fdc023002e198c0ea41c98806024420f88c48123) (ReplayFast.packedGroup 6 0x140c1f643ad828e0eae278851684c724e405088b0810b098c042425b84a23bfc00a825a875300c450141dd8b2a077426040bd86660b5c05e43a183e60a4c380839f86ce0dc439e864306750e6e22f84610f010e4e0188f1c87230f1c712438b973208ac5ce4389847a08d403a4091812214e21c2c5211c650de61338a9e86ef355c560437584ce2bd21b9c56b049e38b21b5cdc517ed0d3e1a78c3686cb14547ae435d8c5a0ffa18cc3191d950d6616b814b00050d4e11d823700310d3e6e28b94869b3aa4161433d8d4a065a151c445054504b60968024867305dc1468e151bd20bd431143299b8a318a193c56d0aa1096e2b58085026906c6292801504b606c20c2c05503090ad6128856b056a17aa191cdf117490c861e782eb11990c7e2218fbc863717a423687a086333f940fe4317895a0842189cceb0f290c46232830f88da38ca0efc1df08a61db429742f1879e2814175c3c7078a01d2171c17312890b86253844303c90b4e16b89da859f3df426042bd8cd6329215dc67102a61b92120c241067e3e3215cc14d18a90ade00581c08567055c3d842a98f8609c47b442a780263d92152c33316010a8e73b8210802f005c3a242a1802e1af214dc0170d050a5600b8686850f005c2d24103802e040a13dc0171e45089e00b8f348423005c7044201802e192a0ffc017096107f600b8d6e83d7005c2d841e5802e108a012c0170049072e19e8287044506de1238e1a83670c8c5c041b18ad637020c2c74d1d9905f61da8dbb051905ee32b822482eb0ad421441358ad617aa091c1430a4503be24c80ef092d03f62b5822681f7371463c40f9927e251c1f3894081eb05ec0c2818102fa23b2077c6211c9d03ae4d38ffd1c4e333429f848b124502fe01783ee814b132c0b288b4814715742e388c8800703e400180f48123005c0f281eb0049021e51e87631409020e0ba84e080db005c21a84231c6e37ec137404b886a0b82011c0d71325008611c85f8803b18d413d40178096005c05f806d002e007401088aa803b18dc00e40218042020c20f80230246234a010c087002f0074041841f07c6008c1f0862f01d6005c1968201004e0aec0d0885c802f105c00b82950891005e0fe80170c5e0f8c1f080270341005e3c780ef042203ac041841d03fa15342a39027002e031c04884c3091e122420e8021026a105c272817301fa032405280a2812312fc04840178046005c20f893b044903be20b835881d70b3c327862f0c263872052c0a510060d3c42440a586ba0d2c40240a381d6201a048c0870366020c0d880a50d2e1a6c0488353071e402200ec29b01f6020c1f183dd002e007420b80870c36028c2f180ef036e0adc150832907a20f3c18283ab071e0e3433380c10bbe083429441b781f6028c2f180ef0536020c2f18087083e105c1ef827f036e0f3c1538f251e5e07fa0dbc61b07c60f740118017071a0e243338d9681df0bc417d81b681470a6c07d80870c36152407780270bb6028c0e582f9060a0f2c1c6838906d50a6e20b80fb0892009c041829b01aa072c05182f9138d0a6e20b844901f6020c0118017004e021c05182bb039618cc17c8305061215541e58215071a0e240ea41cb81f6028c04383e307c206841e7410f8622239207ec0fd112e0a8c40b40fd81fa2054267881281fb134c26a888681f70804041802701f60aec036810f054a22ac07e88550642367207ec083004e0a94169841f0046072c32a80fc8397020c169806d10720d940e58da11049043e07d806d01060aec1d68d5505a60a6c41c87fd1156227418f867d0c061eec395810f10aa34f41a483ce821f020c16982bb083e008c08782248537020c07d82d3083e008c7d0822081ff3d7c6c089e081f7009c07d82a5017d03ee07d81b3004e219c1f380ff10c50416082849681f7009c0d980fb05361a84152c61b0d390a6e013888d07ce21f407fc0ff017d03ee01386a10d5a1a7430e861b01f50a5601382a883670a5401381b305360a94154c2a9017d0a960d9886110e61ab443b429b90c221cc34d887a852b06cc43088730d5e21d20d9c417052a06cc14d83ad1aaa11240138ff50d390a6e0d9829510e60f8c1f0887b0536009c34988770c5e184c2fe864f083e008c38b83ce853721ec439869710e906ce0d9808282470a9c09141b3854e06cc041429580da21e20dbc067051e0f4207dc88110ee0f9c44d40ef87c60f742c785288107020c07d87db01de1f8207dc0fb0c2606dc3f041fd853607f443241c7872e0e820dbc0830fb603ec357869b0fce06dc3f640ef8d5a1fa2041c295038e005c011801d0042020c07782f30dc503be14a80fb01de1f7c30e81c707960bc4196869d0fd21a4c3f64295857a03ea0e3c28f01f6012c03382950c3a1a743f687e1054a0ae415980fb052a005c0e380230d261fa4247864d05c61f42152c2eb054a1f82175c28f0096019c07d82950c3a1a743f642a98c261a72152c6970fcd0a5607787de838f03bc07d84bf0fbd03fe30e869c81df03fc07d83e30046005c1f0801d004203bc3188649075a0b1c04181c70fce0a5435485fd0c261fa20e3c59f01f6192431883e307c2009c2d985fd0fca186c309861f0fc61fa43ec81c71bbe3ac214ac04b01f60bc4033828f052a0f2c1c687d681df11743f687e100961a4c34b87e90fce))))) (q (q (q (ReplayFast.packedGroup 6 0xb9e29e82e68c1f172c59043cb879e0bac1e5460d8cc225321f5c407085600bc6e78dc713121b6c28181ef0eba18342a9433b89e20f1c4a241df84a20cea094c1292021060e06b8d6082bf117420f4071880e10ac0178115202201c436086bf02be1d446a3875b07d60fa46a88e9f030614140ef460d8a56060a305c02f080e102a0cac11502ca40b479081948c1335f461c436581ba04ec0ad83648ba7174c80242938a120b5c1b8829300090c9e2f68151064d181e06e813b1ff10f2e1e58938838b054419f81c4830b037409d81848c0b059456846038cc22eaa300ce330bd917a62f48ea48bd7326c7768cf884b717ac12d45f98ab6345a2facfff2076174c06b45ed895a07922f5c565086e07942e684bd1a9a02847cd418d81ea23a40c6890885ff3ffc81d85d901ad05e617f82fb02f241a210ec5cb0b6904b610e812c831b04440c685ba8bc7056c0b28cb88bbf051409d8c0a8bbb0a3c1c48233171516ee4788945030e242a2d7cffd0b5e35f20c8c1911eb913ce3ac8bea862f10dc18b443d82a201d219ec33d0b0d0d5621e8ce282ef35a46c781a302ee092a162c5c704e208cc590871f1ba23faa078c3550f6900060a2803104e210c42e382351b7e1f342dd86cf000e13cc37380f1058a00022dec0c300e916ee3d187a90f4e1b343938fb51ed60262286c4350a1910f606180c881cb0544109810b01ca01b2085c10b087916d60a4823d0cc23782252c4b719d90e665f18f0f17610d4e1a98398875f10d40ff424b8ad6092c6b48d8f03463c141d784a4812f2d645aa809719e516ce2848f5f04723a622c0c5d50a3b14742b58ec8874315745a5429185220e82089c239022515f621a8580870f08dc1c343d5807615f20f9c22b03e50ede1db83d48b6313c42d8441da08210721d0c1d9074103be46180ee870f00c41c340a58b3e02922d8c5c90d61158e5a98b4f000113461c48dfc86b336ac33f8653098107462b181d0848335b42108240867736d46ae42b78e820cea0a5cbc917ca2a245438096818708dc46786d30d9e1c3437383590c0e0adc26840038296030c4678efd0005134601984d087330e645e0458f8b1e113a2d6c23d0135095e06982568b4b04542cec02d009a07d476d459782ca056c64e4595935203822c8c0d3019e176412b82b48aff01542bf8d508b1305940ad8c068097012c66645819cca0a5437240ff8b8e03fa10fc0d5043d15e62bc84e68aff2d7c36d86750eba3fcc272457d8a1208e458e457b898a36ac51e45798e7613921bdc33314e505de1bd817703990b8e17582e28ae334143348ca88adb056c786400385ae00d400180f107ce002c01b4529895a14a22abc3ad181d15362538dfb0aa115165f9823317e914fe0a38c288a7b3f447e4452f845e08cc6684529829e13121f7c5811dba0fba292cd1d00aa31f2291cc5705ae31b228bc0a1161d14564a98913149d036e32d80da84fb07fc13e450d89660792252c4a51dd5108e1e0842289233a8c0ad8490834f097c0d3450b8ad62d1227acb13031d13ce314862b0b591386284874889bf08e482743f59b1e338a127c1a30682091c12781f6875308f41d44399847a2ee213ec46b07ea3d8c3e0410b8242084c13e810b02f10cd60b2833485bb15ac35c424f85ba17f20d3c901049e15ac1b9833f044a007c0d381a9051a2df418282f3076a3f6c33683990b35136679c8dd301c10aa62e382a889ab12ec24c4485828605a406e84850df23cb2269c231046a0062268c2d7029603c225ac2350ef112c631e8554800300046df4097846a000404b44919a920382000c6d300021b2a1dfc2710aba165c7004297841a19120f9c3bf03e60a5a214c3d90921041e2b881071c190d9e0a3814d00e9000639287a71a8e000219bc22f046a304219ac15d172d066e01f84b08227037409d850905ae07046d483670336067408b8113066e0cd421444b1841a1eda07fc55d01fd12be2818500892312443e144a585ea0a320e9c11503a5127e76186fc88d338cc78240b3822a02ca1d2c6c3022a06ea14cc2d719b5076e15b8da880a311a47194001846a171c2ae8271086218040008d670c4a1f0c07082990b52076c7498051074a3ae2248c6e1025d118e01a823516de25a21afc35f17ae2872167c4311e7d09663388259059212d416740ed81da283a229cebd1b3e3a8a226c165205a3c841d544459a1e19fc32981e4888305941d644159fb6007c20a43cd879a052468344298dda00ec16b80dd073603da211c2311cc20a221efca4f0ec628620e1cebb195a070a1becdab149d0b6638883df05b21ab434d8a5685b30f7c3888a2f0d2628aa098c13102660df41f6417785b205da036c4a700d910562f9841486bf1a941af417b884205ea1c6c38d11cd107e7f188ca883b10cc7d7423f8c5608fa1cec03b1ad50a4e149839c882f3d3c2c444158bda2d1a00bc901002d10462e4844c825f023c0974403949e29343478a1887db004c58343e39232245c349891486a3231c468835111bd0f864ca898d069626721afc68b0d46287a0b0c7af02c229443478a1a86af0d5c4f589fc86af0f841af835713e50f864eb835113bd0f7e3888d8b14961a5450c43dd85ae01d21eaccc3046203221e6c16502920eaa1e5c0a112110e1e16b814b070d0ede11b822d00e90e1e1c380f68767) (q (ReplayFast.packedGroup 6 0xbdc04d40df8ac6346a058c0010006014c05880bb028a00c404980ab017a346468986d90d9a1bc404d8f4b046215c205ec62108d6371420c83f101ae163c26040bb84e23c42058c4350006014c1388093015618842248f110002158c2df805c80a7000c00080531a3a2dcc13e8dc51a4e06545f34053828a00c404980ab08560154787800b00a61b2c6a380b1015e099c0ab80bb16ee34845bd8cb908d637142568121068a13041f880d71b5a113a05dc093015610d42538dfb2076009c31080bb0179014e0188093015636fc04d822d00a610d431080bd8b7e348a029cd2107e6338a005c6051e423c62001c001028a000c0058cf719fa34046e2805509e241ec5e7400b8002024c055800b19e233e46e280d70149002e0188093015601547878d7719e632743108dc508d60fcc5e58e8b198604540a885bc8007129c21a81e51bf600f40008031012602ac310827719e233dc05f8f0f19ea32640fd807502a201b2000c9f51bb61b4c276800100ce000c0058053012610d425381e5165a09dc1d78e3700da02f41688db102aa043475b40bf857a3bc205ec4a7086a079413b8b2d075e16fc71b806d19f636c40a8863e80a7376c3658d47000600044fa800b19fa35140a28cf90bd63d9c2568267079a13c433c8075038a054468789308017000c0008ddb0d96351c4fa803100aa3a3c7878d511eba35dc1338157001634045e58c9d095a048403a8145006207ec1758cff1d8a03f41db80bd1985002e00080031bb61b2c6a3803113ea3c3c7ae8157086a129c10d86c52076170c0058d510da613b421a84a709ce11e410d81e50ca211dc6fd80671e92014c71b82a11b6218a2029c267017e07ec03a893d036e322a005c1e50ab632847c98d031e9216d421e81328007376c3658d470006002c0298d508017000c6ed86cb1a8e27d43ac800b037e2f8c7b380538bb60de4224400ba05a349c2ed84490862106c2e84003837e376c3658d47012602ac00585d900a60bfc224841b0592037c08a902d19b6000c06440df97c60f345e940538016176481d80551aee376c3658d471eba3a3c3698747028a00c40558bbf073219a406482d7046e03cc001400b9bb61b2c6a385db2076014c30b8ddb0d9e1b9c36186cb1a8e0f5c0a28031011e037c0268115205a01bc66d81af0a1208ec00540df9bb61b4c27689f5177a02fc5f340539bb61b4c27689f500aa3a3c6bb84f3177e02fc5f44001828a27d46ed86cb1a8e1b4437f800101be038422e860500a6099c3698747006207cc7878f5d02ae03a46958cbb1ffe0ebc81f86c50242078c33940e9828a16fc0748cb90782067a074cd8f0b7e338c65c822d095a067c15280fc81c3376c36886ff028a18140a28eb51bb600c406f805304da09a413389f50002090c365875b1a8e07cc21580551e1e3d747bc80e902ae0384256812120d208940b18181033d0896365875b01d210d42df84ef09ce0064239847903020ffc15085ff0ef507ce3188d28833f34ac1b980c883031b3c37386d30e8e1c3416b8291070d058e1fa8d2a81c332ec2df85e281bf014c136826913ea00041218ddb0d9e1b2c3ad8d470da61d1c1eb81450062023c11a80e1085601547478f0f08ce3d747bc815702c63ad45ad85050a0e03a406f41378b96379a074c62b06b9037e28182350eb6051401880e901b2037c09b84352076129c27385c308e60ffc6dc819f0c3904de65c8beb19c612b40908137007e083406483331c720f0435b41639bb61b2c6a380e11eba055c2158f79028a08d423380311e1e3a3c02989f50002090c36987470e1a058c0c080e0833f157c2b08e308303117481f86c50cb60f9c81d85c308c5058e22e857704ce2dec5bc8b7719722fac090834501920afc1e0865b05260dc467182d5007e083473c8e3881c327d40008ddb0da21bfc0a280e10c0a349a070c9f500022dcc5b880bb886a00c422484a7075e170c71b81e51b62156c81f865b1bcd014e0008ddb0d96351c369872513ea35440298d29046a2bd2029cddb0d96351c6a889f500023d9c3184001851e376c3658d471d0a1f0c0708d130922055c0008235045a02ec2698121196500066ed86cb1a8e03840ab84911a261f0c742828f0da61e9c39280530176000466e8cb31a4a10d425984eb0cea17241388431084616ac00c855b1335000613885c71f2e000205dc9f5015615ac05d8cdb0a1a324205dc0bb0b7e32c205dc56b04be1434125803f17c5014e6ed86d309da3ce43658d4701c2058c6b384910f8609c43a38725028a02ec6598b6916da060400c81f307820b5c029418182ae048205dcddb0d96351c07081630922344c3e18d6704e20a3c36989f5028a02ac05d85bf1962069c0d587470e4a2d9c06481f307820a64029c053073d03ce122856b02ae06047228225003e3eca074c6e7001e03cc0cf811705dd02fe2ae823b0a1217142c1400b80161b3c3a986d30e1a03a405f4415828a00c42b640fd994603f21a2c5e50be20d1420a463f8712036a31ec46d08ca0a8213ed03b004e10d413e463583f60322318c5bf1a4d18b65bd84351485036e21a903b094e40fc0f285c301b518a60f184c08c4f27d45ec462593ea2fb2311ce370aa118866e280d708950c9e21b846b02f204ac00e83268c3b1e346f287030c821e0230bcbe5205a349230ac4071a49) (ReplayFast.packedGroup 6 0x3120eac2770595038e071847c82d327d40b4804304a602ac0f982490346235c814817b042e07446f48e150a423b4c81382e501de0bcc19c8f1283a3068c782820b083611242a481d503a2116426042178be215cc56241f384ba05a20edc41d038f10cc45941c5880e1bac35f9010834b09c42e481c6833f1b6c3ae80550856101c1fe8e9f0a5611cc01786d90db61d443618f0b00e604440e24169800216041f98c3502d2308c4958c3b0bb6411481d8b930c1630fa0b4c0010b020a3c1f98c350156067c5c98169017630fa0b4c00113ea310c74286dd0eee1b6c3ae86c30dbe1e9c36c8751005e1724138867908223a1c29584130ab605a461d808b880e0b3474f808b07d105a600089f5188610c421984011a2e11cc604816909b9067e000858113ea310c2e48271033e30ec7aa8c3f038e3d9a0cfc0010b020f1c4fa819f041a00fc62185c904e210c455b8ab907ee1f0c77b86df0dba08a43d386ff038e30fc25382870ab609dc2d5812f0cea120410b8157034a04e40c781110f8e0e1472441a5886a1b94137857d0402144c0d241c78dba1ddc36f87a7086219e427881651a5a3a1a0cfc00113ea310c2e48271207630fc33c84f106c5031600080c5033e16fc60b419f818a10d42df8e0b094e02c45e08cd7082e3374094c4070251031600080c5182e30540cf85d9208a35f45c38c131e4e182c608419f800205944fa8c19181a344c36c86dd0de21bfc7a58c010cd2155a062c0c5033e27d46728ce1198a344c36c86f1038e2f042c68f4b1925071e062819f19c227d46728cc51a261b643788f3d19ae2c6c7a5860b1926107466e419f9e8e27d40cf8ce319b2071c0688bc30c1638f466f41c7838e40cc5e141c79326182c66f41c5892607bc22e83b30aa5067e819819f177e33546618e850db638f43618cdb080e40420dbc679035f13c450f419f833e32fc0ca8bba833f067c0d78e3d032a33020d7cbb714ea2ef4689841d0db229fc5d3419f82ca182c7ae8bb70db21b7c37887731e962e9c0ccc5290327196c2d840c581a627d42c88ce519c23cf412b899319ae031466e860b1782163464984f1090906061da8f5b0519058e21a850d09663e1a0a5c1771e0104ce1248ce2820b12040828df480cb019429b82c0825f10d427284e707720a6a092c5c914b9046e1eb873301e50406780825101fb15ac48782e91dde166a05ac199024a099c05a40f384723f62074c04d04e22d7a06fc5c3089102fe04c8d411001014e23682a08003024c055800100a6000a05dc0d71ffd025e67f8e851a55014e4fa80011ffa14ac4d3847301be02fc21880971bb61b4c36587a70eca03a4029827109220e846be85c30baa16a42fc8cb680a700044d38473043e02fc04b8ddb0d961d9407486d309da103c06f805319862cbc5998d7d0176175467f40e9886205947a84097817e10c406f8001043e03ac0a280531ffa14ac01880931afa170c2ea805d0b72157404b809b01c31b4c3d3900c817f037c000821f028a014c0708e5b017d038606f8001043e03ac0a2803101c2348467b822d093e1812070c0df0002087c21981451ffa01a46ed86d10dfe03846808d7d02ca1efc22284f1079a1504650819300ea054427140e19bb61b4c276824300020fdc6be85c30baa03845bc8d2b0efe2d6c284846313c21024230845f0cba157c3b040e19bb61b4437f81450c09037e7aa8000817f338c3028cc681770f5c0008ffd0a5601a41fb855d025e08ec5ad85090efe161c1ed84090c820e6c3af40538002066c1068ffd007e269c245811b1afa14ec3da8deb1c72043422c82be808f0b5414b403789e2011a001c92b0045000605f8001000601540038009017600c423583f31b8a39c41f88bbd17c6004c281803717a6084c3918bae800702fc05d80530002037c001846b07e6371415f80e11aee032411b8bbe81c30fcc6e2846b07e2140c32d80e107263c9c5f440e18aee15741a9905b1bb5000e00080df0156000c14780a701c9037e0298431082a02fc05d80011aee37145d840bf8176014c001828f0002029c026811508d60fcc73883f1003a005479385db0a3e14442248e7708363a2c260865b038e0fc428180bf0aba376c6bb86d3019213b480740bf8032030c6bb8ce081771d6400140538002014c058c435094e37ec13e405380a600040a289f50162349c5f3842f02ca2d82058c9f5028a00c421580551e1e11ac1f98e71002635dc7868cb917d6055c08a890d02a20d52029cdc50003000c0008053016227d402a87591aee3482058c0530006000405880311e1e015414780ad01aa02ac7ff90450bb201746bb8cab01ca18d2058c03100a63c3c02a8003000202ac0588bad150a2a0c2568d7717ba10d428680bb017e2f7c6ed86d301ca0ebc71b84ed17a236c411e80da8177119473e40b180a6000c00080b100a600c47878003000202ac2ed903b01be32ac5ab80e50175037e08080528177176c81d80c903f6347a058c11500aa024c05585d905fe112420d82c91e2a140c8108145006202c404d83930da61b3c0648cd50e1a1b9c0ed40b19aee032411b8cd480a7000c00081bf17b600044fa8d1d08622d4400180ab009a105465480e51a0a014c68d85bf1aee3462029c00113ea07ec68e400393ea00040a280310006014c05d80b101be0fcc6e28f170296))) (q (q (ReplayFast.packedGroup 6 0x2c0d28041003a40c479e842f178e00dc278804d022a32641b38e4c803b010479e842f001e054c0a78021003a00dc64c401d82ca10bc1e3801c801701044fa80ab018a40c4509813901b233dc292800a81b33cf402040c580823cf44fa8cf7032a2f82057c00f0a120f5c0478f8b08ba160c6c08f5e810b08e423f405b879e05e2022c9590a52117432d85b280830104022805b034a02140008c1f09e219e400785c502ca12b42ae842f099627d47ae86df0dba1e9c37f87770b4e0eb426d807507f205442bd4085885e00040d280371805016e4fa8001187a01544fa8001184a3c6436c86f11e96302c36e86ff02ca2afc55e84cb0156002c1d68139185e048419f85510302387a022c0410156264c06b89a7008a016c08687b5008202ac2198621008a016c0b2842f006e0004602800f0002300c26c8c0080b702ac4c980d7134e11ec7fe852b00b610cc6be80271166345c27e826f0a86054425680ab01ae009c2e1842f001e15dc0008e330aea11b426090090cb639e430f86131fba1264132853d00fa04b4042807509e20f82042c3bf001d011602080ab1326035c4d3847b1ffa01a46be8027086622cc00789f50aee00041a78c25008a12b468b84fd04de054461783c11c6615d423684c1201239e42788a0f142a0f9c1784045800227d402080ab1326035c4d38473085e302c27884d6808327d400081bf008a2e544fa80011256176c2248c3d0832059427881150c1606440208c36808b0594265800f13ea171433c84f10bb6145201dc14f02e6098a00ec00f04e23cea007c0af0246069406281ab00760114223801d001e106c04280d905d2034c1e782eb015e10d4064822b02f3051c16b891d0142262a091c0c5035600ec0228447003a003c20d808501b20ba479e80d3079e0bac21a843313ea03440918d211a4e03245f5840705a5048e0b2803b008a111c00e800f0836021406c841901a2090c06983cf05d627d421a8dab0cca02ac0bc876902e6130c820846503bd02be01d8045088e0074007841b010a034c03a843301a23f3c06c8435083210944fa82eb079e36ac16c8185029e048c0ab80af0dba1bfc1d6800f0076034c0228447003a106c0428419079e27d421a80d91b560b641758185029e048c212843301a23f3c0ab80af1e7a33cc5e5819f19f106164fa8045086a003c00e803b088e03646d580d3083602141e782eb015605cc2cb8179929e251434b89488247130c24780f5031a23bc0c485ba81b3106428b84c4812f10842b385690b163f4a022cf93003900ee69f801d801e00ec50981db00c600740228625034a2fa2022c01d0076003c0ed806313ea031402285a51a55011602680c5003a07d481683a50db5007601d800f03b6018c50989f5003a340c5e68c9f01b233fa01dc01d001e00ec0228cfb179a03447058f7519fe061464f4045807601144fa800f012e18940688e0b1eea34ac0c28cba812f0694007812301a22a3c548827113ea025c5f48bb3086a129c1d7903b06ca38dc2e1841303aa36c42fe857f03c640fa091c7c30dbe1c94138800f018a0694091903102a6113c00c85c3068d048e7ff8be8812f41040a7858d12b22fa4232806c808b00ec4fa800f1a522f9413880d12062382c7ba81391a4a350c659403b93ea0074062803b19f61694694403b807600740228cff001e3cf467a8407012d036681686dd0eee1a0204bc0c5005a102a022c01d001e3cf40e28cf48077031401d84350b4a03140fa802d001e3cf44fa8d231a56101c71f403b818a07d4215802d001e3cf44fa801d089201746ad84070d7e26246a3843b02ca025a00ecc71001f000400e800f0bb624ac8228449207630ec5c98fe1083230fc78c819f186a384c09c811509e23932007c001003a003c61d8993007618e461f403b803a000461189f5034a310a007c001003a27d46218c230b92000400e89f51886308c0628271008a2e4c6a886df0e4a1b6c6e28c35007601541ec8ab71572023c1a38019078e069477b829d187e06b421a84a7075e003c71b80d91b623ada022c001003a27d462180c503ea16742028111080e30d4058846b13ba30fc24c83590a96151c2e484c6803b07cc2ec80ab208a0074334812305fe00044fa8c2f028e0112091c01d0cd207cc2ec8d7d208a00042df812318722e3c614853f0899048e0f985d9003a16fc7938669208a03140d58001024603245c88c33080e0b5c80886bf04ea3c5477789e6824707cc2ec9045003a090c05585bf02f23c9c33480011afa3f844fa80c5035619e416e8dab05d2089409181391da23c52121c30b05f204744614225971613c43be412380023c64226819f184d007600081f3003a176482289f501560bfc2248173084a106420d82c902aa048c2628dab044a00042c48dcf028230cc0cf8608844b02ac0b98001172216240a0404580022e54620844d185d00762ec804508d6112400e8e8b04b20552091c001185e2e546058123188107ce2df81f314c227d40008225184205941e782eb09e219e44a28913143d08960f98a61044a03240d2c1a51a2508960f9827108620314000822b078208942e48ef70a5a30e455d8588844b0f04062822b03e609c421881650b9214b20f9ce3d000227d45308c3d00aa16fc6208f190dba1bfc00089f51882110461741699dde0ba428540c582d2) (ReplayFast.packedGroup 6 0x9c4022800e809b0084020801d001e382c01580210b8e15742188055009a08bc1e98f39015e1e540a781531a8e018c3e18bd280ab0074007802b0042171c2ae857704ba015407486750436055c038c1150afa0f1c09c859480ab097400e800f13ea382c21a802b004209c42e3855d094e0a3c2bb80ab082e2f4c02a8b5f0cea3ffc10d84e50afa12040a780a102fa05c41d88e1a809b007425384351bf6382c0268a7100ee2ee2026c01d001e27d421a802b0042171c2ae84a71d0a03a436d86752076105c3ae84e5004e07542398e9f1996054c0364021803a013420b8020809b01c40514021803a129c21a81e50ab6023c026802b001e27d4688815304ba2b2c372802119bd028e00e84a7086a07942ad8e0b011e0134015800f13ea189c0a9825d15961b945e1802188ba196c117802080e3023c0058071001d023e026801d094e002c4fa8f3d0c5a10d45b28d0b00ef054c311404d803a00ac00789f50aee0d240268f3d1c162f843d28caf029e15f2026c01d001e27d40268417005608cc1a4828f0aee0f047ff83cf0afa053c0508999080e1e9465a404d803a003c21a802b0466037c00789f5003a382c54a841717ce129c21a81e50ab6002c31683af1c6e36c481f89590cb62ed41898584803b002c00789f5003a01345f58f3d01a2284c10490310b1a34846938153089e32e406485c306c20d9409986d90826374426f404d803a00ac005800f086215742e38f3d008203240a9825d20622efc5ee822f015d010601582c5001d0076015801d04e2003c0058041019201162e38f691d090076007800b008227d479e8d21003a01c4693401d801e27d4005802b019208cc14780ab1326076c65c85e302e60072020c02b051e002c00789f50156054c12e804116f62ddc6718f3d045e07d469085511d3a17dc2f38d2703b609340d484690bc605cc49b404184ba054c015800b001e15742e38e8501460f4c36c852b162e2c546e887511e7a33542a8802f095e0fba015c00b008210c4052807701e600f459a8f3d19e60f5c01c808f04122f2c02680f9005603240a68551193a15cc06e840d02b604ec74a80b4805701dc00580f3014a023c07c80a90086330c1048bcb00823cf4679800f0aba01140158c9c81f3002c03b80f3014a023c1048bcb0082053c0a98c9d00560322047c00b00ee03cc05280f920622f2c047845d1e7a33cc01c840d0ade32740ed8cf881f3023c03b800b01e6029400780ab029e054c25f8173193a03240ad85b705d61832047c22900ee002c07980a51e7a33cc4fa80ab12b232740478153014205cc227815b06b216dc175894f01f2251434985471295023e00780f300ee002c05280411e7a33cc1eb855d0862023c74580df1f1503ce63880a480ef0294638803d00ee03cc81d4077807a10d42538dfb0c7900ae0a180dd022a0b3c08d86d900ee1bc4015834b0c0d046e0ad89a9059d04167c381e481e710d40528fff001e27d420b84a70aee40fc7328acb12b215e4100809d0ce604342408dad0bce18ec20f809106da1552052c00b0002029461080f3183e18e44c940f3800202940058c210162307401c8435094e00f40798b89080e10ec35f874f059a0fa41d78e370222057a079c001001602946108435094e2aa401e89f503aa03cc31d82a081e70004052800b184210d44fa81d5094e2aa401e80f300a61262079c001014a002c61084a7086a041407989f503aa07947ff903b155200f41b6812f091640fc71d81a081e70294000800b184210d481d800f016230745518aa7008227d42bb80750afa19840aa80f302c6303401f820d0236047c81f849904022ca46d68e38823f029400089f5001630840ea8435094e2aa401e80528237409c2a3848d052d03ce00781390a121574218808f069208e416b85b3023603cc0aa846108aa1e643cd811f0e121b540e0836f06e2067432383bd056d03662e28748814b002c0008759014a24ac61c40a5801600043ac8ab51566010400780a518660fcc2358c151ce20fc400a85030bb6147c28884491cee106c74585c50e921304064838320c902960078759008210c400580010bb641142248b910836101c1f5819f02ae16246c3826704823a4406483d51829010600589f50002010461287591881010600589f518e2340479e84a7086a382c67b8bcf082e04a467e403b8cb64122010c5091d323d7a00ec13f0795002e0208c71003a06940208021206213c400e867902ca132c4fa80ab001614a46d5814112621e5c6d79053143e061c483400b80820084818800f001610bc00e855d07ae29a40b284cb13ea02ac0b98ba90282182c33f8d0f0ca633b464d4021803a01040a980d8803b002c02084cb0156059400e84f100420824818858d0b6e054c171402193ea01045e7804d022a182c7268cfd0276076c650401d82ca007400580410996003c4fa80ab00420f3c175852f007606542e590311786138431340218082054c0a680412062132c055817302ca27d40ca84f1176a04ec485401d808209741e784cb01560594175801d00ea13c40a38945050a249200ec165008213c4265833b11a21da4708400b804200740208f3d0016029412e80d9879e132c00789f505d6069403a86790cc213c4062ca1f1b562872052c1a5197d008600e804113ea094c0698f3d014a336200ec04118e2)) (q (ReplayFast.packedGroup 6 0x4b4278867912e21d8c4bf404580e6057c0df815b13ea058c02683c70baa04bc0208045034a0aa4043404593ea000c039815f03aa129c21a808b0286091c02282a081d7130c1c784c080e7000c1f98133005e01a44fa80ad02c6035c103892b0eb2176c0cf812d0892013c203841b00e625e440d82550d821afc097875b039213344cb40ad80060fcc09989931ffe067c096840709e22362043ca5f1fd5000e043813301d6064c06b8fff025a057c08a80ad02b607d4001819f009e06ec36086f11e96078c2358327089e0d641f881630a9222e20c9c193025e1d642ed89f502c604b4043813309e219e42e2846b06b2293a0c9c0871e4e04ca075c299010f021c4fa8162810f03ac3ac80eb010e06fc0af4087810e04bc001819f1d1a02b2043c12d0b3e03ac001819f0116050c2ec8259208a06940af84070cf213c41e2808681d7000c0cf80eb0baa064c4fa804d02c5064e0ad815f01ae101c6a588db0b92058a075c15b0006067c1ec80ad025e27d40b18f390aba03fc3ca879b08ba1dc4075812d041e078c0c982be81d704bc0ad80ad13ea058c07f845d045e14240458143086a40fc25381d51c6e0a840d0861b0c3e069413282d7131d000e00180ad08663fdc29a81630a563d5410f812d01d6056c09982b71f2604ba15bc42d1e7215742e387950ece4032003c1150e161c3437486c71b52001c0dd411d879e23da081c1a302060c9408e832f12dd00060008522855300042a242a58002411a14ec00107150a66000836a852f0004191429380020ae2148c00115d10a160008ad884fb000456a427980022e8a13ac001174909c60008ae084db000413c426980023202131c00118f5097e0008c6884af00045cd424b80022b3a120c00115ad08e60008c82844b000463a420b800231220f9c0011895078e0008bee83bf000462841dd8002311a0e2c001172d07060008c4c835b000462241a580022fd20cfc00117f106760008ada832b000456e41918002314a0c3c001173906160008c5683030004563417d800231520b8c001173105960008ac882c700045ff415f80022e0a0adc00117e5050e0008a9a82830004627413380022fda097c00117f904b60008bfa825300046434123800231aa090c00118dd047e0008c6c8237000463e40fd80022e7a07dc00118c503e60008c7e81e7000463340e980022e8206fc00118f103560008c84817f000463240b5800231da057c001191102b60008bf08157000462f40a580023172051c00118b1027e0008c5a81330004533408f80022baa045c001153102060008ae680fb06ac07e40798386269203bc679085a13c46cc404d889e03540268041004640ec038c59f078e19e427883de80ab1dcc2d8404d8002113c068903b0082008c5fd804d0cb601546428145008d01560008671079e0bac0648a09029208c449489a3097e164c6e28a1114420f9c63c404d800240ec22780d117f611240268c85005603ea026c0010892106426281390982117481d844f01a22fec11a80990da613b46a985031c4e31e45ad8c5b041a156424782970f8e20347244047846a02fa020c5c90047000483e80230652170c2248001083201042e1903b18ce167c26085c518d219c41ac83cf05d606da020c0010b8640ec06f844f01a22fcc0008c670b86167c2e2867909e231a40158671097e36ac03a8149126100ae20d8419161e08a40ee402380022b3c056859f0046129c21a8fff01a22fcc0f2855b020a3e4c6348dc518c600d401585b500ea05446f98e650cde115c150402b80023ffc0688bf3188e04f421a8f9318d2129c08281e50ab62b3c05680351d4616d436780750dce043406e802b0ae63ada015c001006a11742458b5b1d6a03dc6298503008d008e0008c67085a167c33c84f1004600dc6234023800216345f98145004236ac3428ebb0cfe1d8c6f982f30bca01d41728356804324c40a883cf05d6287a00ec503013d003e0ab837a8017082c16d4001803a002c0158001051e02ac05d400b800210d42248027094e37ec7ff8f5500560a3c00e800f13ea15dc1d78e3703aa0a1c1378db10bfa130420f863b0c36187c337807d010201e42aa8155012224ec69a812d1f0500060058001003a003c4fa8c410056008c02080c90b8e157455a8ab300423ff429585331e8a15440a88c068043002c000801d001e27d4620804d004200ac0118041019209c42e3855d156a2acc61c87c308521b6436f849b1ba21d443928f39182a083401f803915ea08a44b783411bd6140c28983ef1b62366a011c00b000200744fa8c41005601340108b91005e3a1436c86db0ea21b0c3ae8023011630e2011c01d00560a3c0558022809b0074015800b001e27d40008dc5016231045c883f307a63052010c01d00560a3c005800f13ea15dc00080ab186e30cc5578aad0aba171c13884a7086a008406b8f551862420c3e18b5f0dbe19d439284e508f22bd41508337007e08341fd85211bd5011601f820d05be25ba010c001003a002c7ff8c32803b007400780210aba00ac2e3804501d219d410d81570aee01c400e8435094e003c010855d0056171c02280e90cea139423c83d31e7a01340a9825d161601b2022c01d094e10d46fd8e0b1e7a01140268bd1150601da022c045009a008400e802b001e3cf4705841705522f6a022c02b0042) (ReplayFast.packedGroup 6 0xe42037c06f038901ce0a2813b170901be2ea8b4880b7079c36886ff1d79005e00b89f517c1005e07e8017202a2e3200bc01717be01bc5e3805b175a079c36886ff027a011c32d80fd150a2a0c75e8bdd05c20c4481f401781fa09ec00b8bd117ba01bc5e3859f01fa10e422283c30baa0f3c092401781fa10e4542801680b701bc5e380fd087212b402d823503fa2f7a02dc31500b62f7c0378bc709da200432d8fe91be62f4202dc4ad00b603f2038c2350d9a374404d880102723dea037d05f01f9019e5a4844f0002035a031c00102bd016e21c81fc80ab10e422240459e962eca021c043086e0222021c043014e00f4033905f0481010e0138b49051e0bec17e828d004e4164828403b81ae34fa01bc00100120352003c115006d00162a087a0800300042b284370bda00042e6825a8003000400280ab04a6018a002c00702a606ac0b48004800f000481982750076001c112403b9e0200141a48168800b000400280d3024600ec112814700863c0408080aa8087000401d8225206609d4002811501a6048c0508043008a02ac16b822b11ea0d0c4ab4045800a034c04e8044808707bc0fa9075015500ee000903304ea054c003c2bb025219c433484c903be11743774005800200140f88224800b00041a480050246033c0d840058002361405582d7206609d414781f5045605d481981e104a2255a000c591000a01bc2b580070a1a05347dc800104a217546ae85190a1e14742cc8eef0cb600ec02a81f5008608ac13e84b703fa053c3328db11d1501560b2809f094a045405182cd00aa1b1a021c14d12ae010c0b282d704f9010e0a6856b1f7212944ad840701460b5c090403b8ad60944003859f1e0a0054814400780860944003856b0b3e16fc1e787430cca1ca4488801f002a06a405484bd03fa33b4223809105d601e44d185a11341001e2b5806f04a2010c1e782eb0e86001c2b585c90b7e196c33287291222005405484bd03fa021c223822b0075001e6c281a3000d010e0f888b7088e3e4a01dc0710191001e0bd8135088e07f2002c2510b3e010c2ea806f04a2082453081870782051c0b8829d00fa053c0b4805b05690006128820900023d1c07e400180e601bc1288f470ad6167c2df8d5d01be140c00081a7007500060c281f5023e00041158007000901ce128859f0087010c0a5406f80de16040c8406f84a2082412b8f4701f601bc05f84070ad617542cc81ab116e0ba41ee83cf05d6276a037c2510baa092c01e84330631018e02180459e0209840bb403b80ee07ca004cc710aba167c79e804500de053c00480fb03ba0f5c08a8d7501e610d42538063020a00ec05f400980e60f5c0378153029e01142ae8009041604540628d75019103162cf8435094e018c0828121007711cc01bc407069a0b32004c04500e601bc0a9814f001231c401b8233078203140d68115007602844c98321080e0702062c3c10b3e054c08a81d30116027c124803b80760472045c153029e10d481d8fff094e018c0829009013a0284240899911ee101c1b6832512de028a039c06f02a6053c0228f3d001200dc0c281f3023e08cc1e0811503a6037c81d8fff049200ec80488f680df002463880370aba01cc1eb806f045202a4021824303220604119817d052615440d685f700da35d404f40739e7a0024708818480df0114638802f00de170c2e384491afa3a2c05f845d009e101c097406f801231c40378e11032101be0048c711c2206040b2806f011605f457a826700e5022e1e083490aee0f3c2be8661010f167c04f84f10cf20312039c5510ae62bc2037c3d70aba1c7c38e8dd11c02196c3728529013e083c0d64045801200dc0b88e1118e200dc004817104ba053c02280430132167c12481a302f6085c0e88de9039a148481382e501de0bd4179828d1e25011601b803b80860924081400998e200ec01b8f3d01f603f42e3822f03ea3cf42eb8115005a090414281ab0e3e1c8438386c300de002402781bd037202d428180012096054c2a8403b98e214241eb855d008a109421a843300e6021c05f80f3080e29a46b9875503ba1d5c03a8df309da00ea043c3d70aba171c07f847513c21174203879512b203e410781c080e70f5c01b855d04ae03a407f8a6908ba25640e2404587ae06ac01b855d0892112c2e1804504ae03fc11789e1078e11743ca8959038a083c074903f15960ba41e78179030d011622485c3008a01cc74680be80e7167c20b81db02e61114079831d03b90116284855d01fe08bc0fa89e1036a1e6400486c30e120eec0dd403781a2112c212903102a6053c7058045019200dc105404598e240c40a980d108961094705814f11c206cc02282d7035a00dc04f4045879e0bac45f4003808a07bc001808b028627d403987590b7e3ffc253828703aa021c06b803f1c6614843378d0c810f022c0a1830f207d01ce00183f3026601cc0af802f010e24ac2ed819f0892013c2038419025a130422e812f88de3dfa096c003010e176c224841b04aa04bc09689f502c602b62e284f10cf20df2043c07302be035c0564073825a27d40b1804503de06fc0ad804d078e13c433c8073143e111422388d080e7058c096867909e2000c1e782ed185a1d8c4aa815d03c612b46f98151071a04c2022c00300e6057c10689f5037e058c0ad83c7008a)))) (q (q (ReplayFast.packedGroup 6 0x5c21c8045001600cc02c807902720544037808717222fa45e582351f621b4c36584ed0e4a35140628beb008e3ce432d8bbf0982091c1ba809c818b04e41458211013a126c1bf82b30f0d021e0a8806f027201e4019815d1e622e240438f4a81530f5c02c80791e6218645c940a780e6005c1eb8045001600cc02c807914ca2a4408c8a97151a29f4046855d0b8e10b411a8f8b055e0544536405380b201e40298b92811312a47ef8d570f5901ce039803300f202240538b89045e0fcc5c340a7806608d411d83f3176d0226019805900f22e4c5e6822d07e62f02039c00b00b201e40398b9317d202247538bb2811310e403e4073887201cc03ec4ad02560544709407380fa01e45c280331712002c5c88f4b00e60574043cd450df62b4203ec7cb0da61b2c2768d4500fa02240228033176a021c5d4408981ba1f2c3658d450da613b47d28045001600cc5e58beb010f3e3c6a9407d828a10e4108849b00de37dc3d98ece808b021c05380a913ea09d42ae804507b201f411a846b001603a415781c50b8e00d43e58de50da6196c2768df30111021e04380a708d600d403e80a912d21b2c6a280c51e9601ba043c0a708d600d403e80a912d21b2c022808d13ea002c5458a8d17d630ac23684650936021a062c4390bda11b42328043048638ca054c0a708d6005c02c89f5001600cc13c8be917da10e4222814500a619e427880211765021e71980a0808b021c03e80a700b201145f289f517ce15740058be3085a08d42e38a89150e023422e83d7117a12d436986cb0a0e141439287a703f21c0c24e87350f2219e457a85a704d614c2022c045010e002c074807d014e01645f48235124e115c21f89f517d62a34545845d01fe22f45df86d309da1c9429985371fd22bd406482672072093a022c04513ea09d403080a700fa01645f68235152a2a5c219843f124e115c2358017117a1b4c36887250dfe14cc27885cb08a60e44037813904de17b2022c0a70866016423684650086090c0548ddb1c661b2c2f68d45008902a603c80331326035c21f852b014e11ac00b8d7d0b8610b403e855d01c222f2053c9f50016016403c8003172629945318b91172a10e42ae846b08da119400b83d71aea18045c2407d801600cc5e589f5179e01645e6855d08d6005c1eb807d1aea01ba03ec03304ae10e401e8a7d062217b2031c2f90612085413f405f8b96175a029c00b006601645e6845317d1002e21a84a7042201e400584a714c6299421a81ff1c6e36c402f805300f2002c81f865b1cca129c21a8e3700fa00cc5c48b950b8e298c532800303420a840548b8b0bba187c1e08e010f3e1c9c57a829f04ce07bc80080c480bf01e4005800304ee0b82029c06300f200cc0058b89078e01f45c3822f172a129c5318a65086a016407f850908ba38dc81f81d5034202a41e78265133d002e019807d00a608d411d8bb704ae3d3c5e482291c0a2f3c04684351bb61b2c615849b0016003e0b68df4801701f402982350066095c7a78bc9011a08ec5db82291c0a2f3c6ed86cb1856126c53e803d0712068c007805f03ee002c289828704ee093a02fc1a300be080c14181ec801f01f402982350066376c3658d4514fa08ec5db803d0712095c7a78229086a029c17a830103d20ddc2a78e1b001e01ba053c1a31c0a14e40fb84f90015014e0198079017610d481d85cf094e041403e82e10ab6170c06680a70da613b42c2865b207e115c0138dfb00a5033681d85cf0b8601f404684cb00662f3c53d8a770aba3d3c5e480b1002e00d41448de50b6a1b4c36586cf0cb6197c32e807509da30ac373903f0dca37cc2c1845d027201bc2848505055a3c6c25180f7022e1782062c31f02a9029e6df807da07601645488a8f086a07fc03e89f50a82151c31d85010bfa0b2c23c82d080fb016413c807d15222a3c21a81ff094e0b841088e3704ee17f46d88fd30133042424c407d80fa113a019c0590066417c13c4033a0be00ca043c46b002d00ce3ac80e900f2000c04c80a7010e0fcc0b8823b0066051404d86cb1a8a3d2c072806e810f01e40018145002e0f5c2ed80a70eb2174c07484f104ea021c2ae842d0b8a0314256815112663aec489893c818b01e4001808d00de0cd425083c8814f029c0b880790006061c11e8149119e1b4c3a382d720a9029e03c8003030e08f41f98035029216b436984ed01120a5a031c0b1002d0166053902100b203140b84059814e175402c80a70ad6175416480cd00c6061c11b903b01d209140e1808709e226b2066c0c5014e15942e680cd0592061a066c0c500c610dc2b285cd0292233c368903b0bda1bfc07483350755031618680a6815308046b840a78baa019a050c43903c901e603c80c7014101e64fa807881433efc6b08078813b126c21082210446006c1998127018100d601a8029002d02267f58186810f03a433c827480f301e4004827480fb17547df827880f3000413c406f80de2e1480a81c480df071421c806f20ba2ea2037c1c5087201bc7c98bb280df051403780171f621b4c39284ed14da29ac11a8af504ce27d45da88011e72196c3018ba71dd20d0421085731fa501be0e28079018e02c403740799f7e0712037c1c5019a2ea45c2803100e62ec40378bb312d21b4c36887250dfe07140668ba9046a10e427885cb123e) (q (ReplayFast.packedGroup 6 0x40068007003a008c4fa802b0006163481880d102a600c401cc009006e01dc0a04031815e0a44572812903be08947a583c10dee1bcc38687470dce360c08980aa8057008c0158235028a3ec436786e70da61c9427686cb011a27d40348039006204a413880f90082011c6158d530cb6126c32085070a0a0da415683c703f62bd41f380f7053e09ac08740318056008c2e58023028a3ec436886ff0da61dcc4fa8031007608e2018c02313ea05147d886d30ee61b4437f803f00561e9c213803105221574729403f80762b92018c023028a3ec43678057005608d436886ff0da61c944fa803109e20f1c5688af5032e0a7c0b381d9022e1c0438c826c80633ec436886ff0da61dcc01d402b804605147d886d10dfe1b4c3b989f501aa02bc020803a804727d4011401d8072001c5098003028a02543658d45003a03cc0118f4b0b5e345c0ee401d93ea00e45098003028a025436786e70d96351436984ed1afa170c003801d0056035479c82350aba160c04f8503041a066c08880f08057001c6be85c30072284c0018145012a1b4c27686cb1a8a00743d389a71ffa10cc7a5802b021a050479c87b5035900ae2e1852b085a17b42ad900c803b284c0018145134e10cc01c80af025208d47a581df0bda156c6f089e10cb602ac15f848b03350006006807b003a00c400080238046048a000c03100f600040018145000e3ec436986d10e8e1bfc2ea8449009a00ac094865b0ce213c41e38225079e065c118892506e212fc076403b89e20f1c33c81970d66044431b84970932115c243830305da1a1450f4031800200ea00ec07b0002000c2ec8d7d208a0164747800a801b00341318001000e00fc001800b022a00c40a282850482037c2ea8f9300ce106c00e8255023e011427883c51c8500fe131800100060514142824101be01ec08d804d0bb2025c27880770cf207cc01086690bda1cc46d58763023e111c1a8400d800e037c4fa811b0012157400181450062012c0058115012a003436881f30dfe016c0fd80ad007d016e2ed8fc301f5012e00480030aba06fc07d8047001a196c33081f3007f37cc08f4007886a129c1088435094e37ec003803f2076009c025403f800e01a402d803f094e10d408d8145006206fc7c980230082098c1e381fb00da15740388969008e1e7408f871f0d9e196c6f98af5053e1b9c26081f304d6117408784e880db10d411a822704c500fe01f805b8006382c25384350422001a01fc4a7086a084402d800b086a11242e181bf1eaa129c2df806d024602bc0a28ddb078e08d436984ed0e4a0a7c0f781e5020a036c2ad848909161e744f082a70a0602ac2aa803f09fa0242036c05b086a112c02184a71bf601b471b81ff03aa3f4c6d885fd0c260262036c435001606fc01181450086129c6fd80470cb618f4260405b80d2001c04985f4801b00347594059816a06740ca82390002000c2ec9045003a001c09080f90892113c20d802b078a13c412a8dab0cf2287c05182b1046e26b2022cfb1013608dc0c24007816210d400b800b008a1d642df82631ffe129c06b8417020a09a4239800680a7101c80c82c2808b1d6400b8009017500ce0fd8120802f005c001800b006602ac708800b002e000c6388123006602ac12e82250782045400080af04663cf408d814f03be074c0458128806731c40918001015e023c04081f5045e00cc11281530aa2179c2fb8153011e02040368e33049a05340d4812902e63c140ef815d126d00ce00080af1e7a046c2848c71024608bc0fa82d7010a0e7438284071a8a08e420b81db02523d2c0ef401d8bb2096200bc0170016007409180330236073c4958238806704a409183f3015604546ed80c30d9608946a28f4b0216077a00ec0170eb2048a00bc093051e005c05d8128802f0074057800b1b861b4437f8235002e0894147809301ae13c41e38ebd03be37cc45d88d1071a113a00ec017044a0a3c049801d017a046a00ec28f08a6069c0ef4017802e002c0a482311d5e1b4437f9016802f0a3c04980d709e23ffc094400b80a600cc12b80790006007400b800b01d2011418b84530389011600e801707ae014c02d818700b209e401982570b9601e40018235011a002c074804504ea15742168f8b02a202a40e2401d80b2014c13c806f04ea157401982570b9601e40018235008a00741f8406f80a601e4019818280b7014c02c827900b615744fa827480b7016402982790066095c2e5807904e6000a029c08700b601cc022800b0066016403c80530142130c26081390cb601bc5c88be91796011c5f5406f8aea156c005803300b20bac1e7867f00de00d40db8bd917da08745e7406f80f206dc5ca405380b600cc1e788c100e6005c256806f00a612ac00580870cfe016c01982eb0842016403c809d02ba029c6f780b900660bac2788944814f12ac25484ad1dae056475683030f9e121c4a2894f099e250a04ec00b006601e45c88bcb01922fac09e8661008d021e02d84390066016403c828b062e173c083405b80e6005c21c8045014e021c2648f810986196c33785ed09363f7c04e80c500b602a4037405b887201147c085ed0066016403c8bed179e2ed402d8b94818b39641c08ee2813b01e401c800b006601645c88be917962ec40a282350b961bd46f083330aba3b8c5f5408780e6) (ReplayFast.packedGroup 6 0x2aa006c00313ea002c0088013006a0074017803d1afa026422285c30a8214ec299800f00de029c03a803700720a548448499124212f408480a1001a156c2da400f8016007404c89f51afa14cc0328541000600f4222809708f6120c0e3802d002600d402583e5008606842a880a9007237cc102810d00920254012803f04320cac26a80a0801b004c00580350096007404b8473000627d401e844508f602640e383d70086015c028842d09e219e42ae8dd500e617b40108139008100262e1809a800727d4253801701360184001800d0989000e048809b00c2129c05089f5006607540218007002e0134007800b002200242be80451cca010427f84fb091612242aa80e70006086c02c805b004a075c024400393ea1cec163800280c30184051400993ea002400b8154800b001404d4079840239ca018c031011501c6299809880570c1c18482f5060201c4015403183ca0564018407791aa05541f1406b814e114c0db8ca680d312e401c40618966018401e81eb05363d24725809280cf0c2c17c85a31185018e19585a28017002c048404980d20122005c0630015017e0e3904c80ab010c7e94045808a1532007c045001d01360228dfa807700ec04f808e808313f41374037803a025c23d8139006a012c0e3804300ea04fc0a4826f1a2e01ca01ac993003b007401a80910096013c00984071d1e3dfc02b86bf0eb6004c747804f080e27d4019905700a100d6048801d00ce129c050855b007a012c02685bf010611244fa85c304e6002403a401d803a0244025804d028a376c3658d451e96021c265803d13ea01ac22284f10cf2008200ec0410026101c265803d13ea111474784f1130a0142009c007007a004404280910096018c04080350892170c4fa807b0aba16d403a80090122012c0408145007a27d403d807f088a01dc33c84f1004201e2008c03d1f25001e01b800b13ba140c00980070166004c1e38011006e002c00381f5007a010c02089dd0a36147c288850313ea11ac22480b106b2310412185470a9230fc06c8e771b1a03ac0644011802600dc00580070082277428d8503007a01f41e381f5022a074c604822f003a017a003c01300820fcc01b800b007a00441e3800703a601f460040078022015400983f3006e002c4ee8503007a370c00386d10dfe3af44fa807d1929004602083f3002202c460a4011802601542e583c713ba00dc0058503046a370c36984ed0e4a160c57a855b04ce015400980370016370c36886ff13ba140c003804307e600f40a28115031e055c04589f5048600446398ce280ab277428d83f300aa02c467040558026277428d803d07e60f1c01b800b03a601f4649400180aa0002044c089000102860508000801f003c0004031806237ba010c031004102b601884d0815713d400040a9849e0002053c03105d502960e58000814705fc000409f80620bb204ec0311aa901d6018807481372d240004099887e000204bc927000102563e78000812737e400040919f7e0002047c1f70001023601885b68117030400040878062326a042c03119e9020e0188cfa810300c460e407f806233ca03dc03119ed01e60188c9880e700c4601407185060002037c031079d01b601883d080d700c467e4067806233e2031c0cb000101860b5800080b705bc0004059816e000202bc031184101460188c24809b00c460f404b818e0002022c443000100f621c8000805b0184000401d805a1c7c390870715d9004e05880010062004c00e803d0082277428f851107e600dc0058503087201146638c25167e340411d8f911cee13c40a281150da61b440f284ed0dfe156c19e8582808b0004018803d13ba147c28883f3006e173c03182a2803b00c44ee851b13ea340a009c031000227741f9851b008201146628c23006e002c08a80c300ea10e4288851f007a2ce473b81e5003a39c40098213193e01dc0588cfe808b000401889dd0a0601041f98045181a036403a84390a22147c01e8aa91cee079400e8e710026084c601807701623082022c001006217142ae89dd0a060fcc01e851f0a2210e46ed86d309da41242c1865b04762c1473b81e50aea3f4a020d015000100fe6ab8000802b00c400a403b80620bd42e0403982c200e434f86930d5a28d201cc0390d361a9c52d403994621a345194037a0fa0002019c0010872129c0824031a0be0002015c0830001008e1af8402803b11c40284019865e0cc424a40179abe000200ac4f705cd00360aa80098002129c2218dfb00860b842ba85731fa609dc0d04007846a01fa001c18d01ea16ec0c4818b11dd00064fa8009000e0004021846b04860fc428f85111cee11ac260865b1e3e0fc42818f3d00060fcc0058115001a0054061828100310056052817d0aba0a9482d83a8801b384c23584c107060e5c2358e71002a3cf40068f570c4100362358e71002a176c03540099b8a0002003c0011b8a005a000c009037e00242e98017000e003400080091256002c6388003039e03e400e800b039e3cc40e0401d801a001c0678003039e09a42ed8033015a37ca004c001001a001c00e80091326035c0ed89f50072005a004c9f50016001c00b80090006051474780f904d202fc11a80471d4e196c0e08df300650026004803704d2097c02784071efe1b0436386f10ee63d2c0cc8140803b))) (q (q (ReplayFast.packedGroup 4 0x4400b80471d1e017200bc00b009e000c0298c32802b003400180111872011c69240138132001c00680130cee0f1c2788a1713e6283c4ef83a30c221cf43de823f1d6228542a38a1a801f001c0078013001a0f1c0d74013800627d40058d2118823a3c693400f801600340038003078e003c5068013008e30cc2038c388027000c00580110c2a0172007c0130019001600189f5002218cc00285f30bee17ec254846500aa130c1558151007a00ac29c847b012d001604d800f0c66003400189f5001600442e180270a761504020803d000e028404885ed0956012c01280390cb612e40028499005a412c02f85fd0062187c08482671d5a005411480170786183c38f86cd1ba202b47008c370bbe248200bc00d0016005c6e186d30e4a2bd200ac039000e003400189f500221eac1ad80150192005c0358076804b150401386330006002c037809f0aa201c4243802180c6125a007c00f014212f425d809b0a8200e424c806f011a029404e401d804628bc3468a2c801f18cc21084fd0aea015400780430341003e319842109fa15d402a81390aea0044339841b052a156c309865b001a000c0058091000a012c24c81110212003c00b8029026d005e00180c900de00344fa8c2f00270f1c0db400f801a00241e182330b0a1e6c3cf86ff0e4e) (ReplayFast.packedGroup 3 0x3424b809d06560e9c044400985f20c140364007801200f4008800700de003c16c80790029003e003806f001d001e00380050132010c01e800300160544009809f011a08142438091004218bc196803b0eea006c0454013800e002400782d90c5e004c00ac01d00461a9c34d8a588027010c01e84bd0fe1003e00380050132000c0058067001a1e8425f8038801b010c2a3863b0a0238cc73b80a0800f04e40218007007a001400180110bde11442f985f70952119407180550cb60aac1c7834902a605441ca8397070600ac006845b003e023c00c83ed0bd212c2006c47301360264003800f002619e400a800d0016)) (q (ReplayFast.packedGroup 1 0x154410082ab0ce6003418d4009800a001c04d8009013200f400185f71c6e003403487a080130264021803d000601bc04f80090aa217dc2f38e37090e) (ReplayFast.packedGroup 0 0x189f50002002c03380110136001c0028099008600f400180090a4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25817 : (runProg 6 (evenMask 217) (s25817,get4 s25817 0) p25817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h38 h64 h74 h80 h85 h102 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u108 (R u104 Z2472 104) 108) 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1015 u52 52),Z5704,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1812 u100 100),Z6918,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨Z184,Z4612,Z184,Z184⟩,⟨(R u85 Z1178 85),Z5986,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2203 108),Z7142,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z534,(R Z5005 u112 112),Z534,Z534⟩,⟨(R u91 Z1387 91),Z6353,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2537,Z7680,Z2537,Z2537⟩,Z3477⟩,⟨⟨(R u16 Z783 16),Z5405,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1535,Z6704,Z1535,Z1535⟩,(R Z2774 u38 38),Z3774⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5739,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z6977,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z287,Z4696,Z287,Z287⟩,⟨Z1229,Z6046,Z1229,Z1229⟩,⟨(R u37 Z2291 37),Z7341,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u64 Z3277 64)⟩,⟨⟨Z631,(R Z5138 u100 100),Z631,Z631⟩,⟨(R u91 Z1421 91),Z6449,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u116 Z2582 116),Z7761,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3547⟩,⟨⟨(R u65 Z859 65),Z5459,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z6743,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2811,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4396 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1123 85),(R Z5782 u100 100),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1998 101),Z7029,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z352 u69 69),(R Z4832 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1251,Z6105,Z1251,Z1251⟩,⟨(R (R u110 (R Z2376 u102 102) 110) u112 112),Z7503,(R (R u110 (R Z2376 u102 102) 110) u112 112),(R (R u110 (R Z2376 u102 102) 110) u112 112)⟩,Z3352⟩,⟨⟨(R u10 Z676 10),Z5259,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1482 85),Z6497,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u116 Z2678 116),Z3596⟩,⟨⟨Z908,Z5537,Z908,Z908⟩,⟨(R u16 Z1620 16),Z6803,(R u16 Z1620 16),(R u16 Z1620 16)⟩,Z2858,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4516 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5946,Z1140,Z1140⟩,⟨(R u10 Z2137 10),Z7107,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u65 Z443 65),(R (R Z4888 u8 8) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1354 u74 74),Z6151,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2424,Z7558,Z2424,Z2424⟩,Z3390⟩,⟨⟨(R u16 Z731 16),Z5337,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1514,Z6560,Z1514,Z1514⟩,(R u37 Z2708 37),Z3656⟩,⟨⟨(R u91 Z967 91),Z5602,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6846,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2929 57),(R (R Z4024 u8 8) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4164 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1029,(R Z5713 u100 100),Z1029,Z1029⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6929,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z192 u100 100),Z4644,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u85 Z1189 85),Z5995,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2252 108),Z7170,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u91 Z548 91),Z5062,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z6358,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2560,Z7694,Z2560,Z2560⟩,Z3491⟩,⟨⟨(R u16 Z790 16),Z5431,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1539,Z6719,Z1539,Z1539⟩,(R Z2779 u38 38),Z3783⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4320,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5746,Z1095,Z1095⟩,⟨(R u37 Z1970 37),Z6983,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4720,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1236,Z6056,Z1236,Z1236⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7353,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,(R u64 Z3281 64)⟩,⟨⟨Z643,Z5144,Z643,Z643⟩,⟨(R u91 Z1425 91),Z6457,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2592,Z7794,Z2592,Z2592⟩,Z3563⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5471 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1584 91),Z6767,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2829,Z3825⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4424,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1127 85),(R Z5788 u100 100),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112),Z7057,(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112)⟩,(R u121 Z3132 121)⟩,⟨⟨Z385,(R Z4843 u8 8),Z385,Z385⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6116,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R u110 (R Z2381 u102 102) 110) u112 112),Z7512,(R (R u110 (R Z2381 u102 102) 110) u112 112),(R (R u110 (R Z2381 u102 102) 110) u112 112)⟩,Z3359⟩,⟨⟨(R u16 Z685 16),Z5264,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1500,Z6524,Z1500,Z1500⟩,(R u116 Z2686 116),Z3604⟩,⟨⟨Z922,(R Z5547 u100 100),Z922,Z922⟩,⟨(R Z1653 u80 80),Z6820,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u64 Z2868 64),Z3879⟩⟩,⟨⟨⟨Z141,Z4536,Z141,Z141⟩,⟨Z1154,Z5965,Z1154,Z1154⟩,⟨(R u110 Z2148 110),Z7115,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u110 Z3194 110)⟩,⟨⟨(R u10 Z469 10),Z4904,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R Z1358 u74 74),Z6163,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2431 u112 112),Z7634,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3417⟩,⟨⟨Z739,Z5341,Z739,Z739⟩,⟨Z1522,Z6589,Z1522,Z1522⟩,(R u101 Z2734 101),Z3670⟩,⟨⟨(R u91 Z980 91),(R Z5616 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1734 u38 38),Z6875,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2933 121),(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4188,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1034 116),Z5721,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1883 37),Z6949,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4660 u112 112),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1202,Z6020,Z1202,Z1202⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z7311,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,(R u64 Z3269 64)⟩,⟨⟨Z565,Z5090,Z565,Z565⟩,⟨(R u27 Z1396 27),Z6366,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u116 Z2570 116),Z7703,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3508⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5440,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1543,Z6726,Z1543,Z1543⟩,Z2792,Z3789⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4344 u112 112),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1109,Z5750,Z1109,Z1109⟩,⟨(R u37 Z1974 37),Z6992,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z323 u8 8),(R Z4773 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1241,Z6066,Z1241,Z1241⟩,⟨(R u101 Z2316 101),Z7365,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u64 Z3288 64)⟩,⟨⟨(R Z666 u69 69),(R Z5177 u112 112),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1429 91),Z6474,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2618 u52 52),Z3572⟩,⟨⟨Z894,Z5510,Z894,Z894⟩,⟨(R u91 Z1591 91),Z6774,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2834,Z3839⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4456,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1131 85),(R Z5850 u112 112),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2064,Z7066,Z2064,Z2064⟩,(R u121 Z3142 121)⟩,⟨⟨(R u104 Z392 104),(R (R Z4852 u8 8) u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6125,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2389,Z7520,Z2389,Z2389⟩,Z3376⟩,⟨⟨(R u110 Z707 110),(R Z5276 u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1504,Z6534,Z1504,Z1504⟩,(R u116 Z2695 116),Z3633⟩,⟨⟨Z932,Z5579,Z932,Z932⟩,⟨(R (R Z1657 u80 80) u128 128),Z6829,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u116 Z2892 116),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4552,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,Z5974,Z1158,Z1158⟩,⟨(R u110 Z2160 110),Z7123,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u10 Z480 10),(R Z4930 u112 112),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1378 91),Z6245,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u64 (R u16 Z2445 16) 64),Z7643,(R u64 (R u16 Z2445 16) 64),(R u64 (R u16 Z2445 16) 64)⟩,Z3443⟩,⟨⟨(R Z771 u80 80),(R Z5366 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1526,Z6594,Z1526,Z1526⟩,(R u101 (R u85 Z2742 85) 101),Z3739⟩,⟨⟨Z995,Z5649,Z995,Z995⟩,⟨(R (R Z1759 u100 100) u102 102),Z6887,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u121 Z2939 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4272,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1081 85),(R Z5734 u112 112),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1895 101),Z6957,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4680,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1224 u8 8),Z6030,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z7333,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u108 Z600 108),Z5101,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),Z6390,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u116 Z2578 116),Z7736,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3539⟩,⟨⟨Z830,(R Z5454 u100 100),Z830,Z830⟩,⟨Z1548,Z6734,Z1548,Z1548⟩,(R Z2803 u102 102),Z3813⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4364,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1113,(R Z5767 u100 100),Z1113,Z1113⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7004,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z334,(R Z4798 u8 8),Z334,Z334⟩,⟨Z1245,Z6092,Z1245,Z1245⟩,⟨(R u110 Z2361 110),Z7390,(R u110 Z2361 110),(R u110 Z2361 110)⟩,Z3322⟩,⟨⟨Z671,Z5211,Z671,Z671⟩,⟨(R Z1469 u21 21),Z6484,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2646,Z3579⟩,⟨⟨Z904,Z5529,Z904,Z904⟩,⟨(R u91 Z1598 91),Z6795,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2841,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,Z5871,Z1136,Z1136⟩,⟨(R u121 Z2106 121),Z7086,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3155⟩,⟨⟨Z406,(R (R (R Z4861 u8 8) u100 100) u112 112),Z406,Z406⟩,⟨Z1329,Z6132,Z1329,Z1329⟩,⟨Z2406,Z7529,Z2406,Z2406⟩,Z3384⟩,⟨⟨(R u16 Z725 16),Z5316,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1508,Z6551,Z1508,Z1508⟩,(R u116 (R Z2699 u100 100) 116),Z3641⟩,⟨⟨(R u27 Z941 27),Z5595,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6837,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u104 Z2901 104),(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z4584 u100 100),Z172,Z172⟩,⟨(R Z1174 u21 21),Z5982,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2197 108),Z7132,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u10 Z485 10),(R Z4956 u100 100),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1382 91),Z6258,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2516 121),Z7655,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3449⟩,⟨⟨(R Z775 u80 80),(R (R Z5375 u100 100) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1530,Z6683,Z1530,Z1530⟩,Z2764,Z3755⟩,⟨⟨(R Z1011 u52 52),Z5662,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1773,Z6892,Z1773,Z1773⟩,(R u121 Z2943 121),(R Z4096 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1019 116),(R Z5708 u100 100),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1813 u100 100),Z6920,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z189 u100 100),Z4616,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1186 85),Z5990,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2205 108),Z7143,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u91 Z541 91),Z5010,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z6354,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2541,Z7685,Z2541,Z2541⟩,Z3483⟩,⟨⟨(R u16 Z784 16),Z5407,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1536,Z6713,Z1536,Z1536⟩,(R Z2776 u38 38),Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5741,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6979,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4704,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1231,Z6053,Z1231,Z1231⟩,⟨(R u37 Z2294 37),Z7348,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u64 Z3278 64)⟩,⟨⟨Z639,Z5139,Z639,Z639⟩,⟨(R u91 Z1422 91),Z6450,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u116 Z2583 116),Z7766,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3548⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5460,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1566 27),Z6745,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2813,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4400,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1124 85),(R Z5784 u100 100),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1999 101),Z7034,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z380,(R Z4836 u8 8),Z380,Z380⟩,⟨Z1254,Z6106,Z1254,Z1254⟩,⟨(R (R u110 (R Z2377 u102 102) 110) u112 112),Z7507,(R (R u110 (R Z2377 u102 102) 110) u112 112),(R (R u110 (R Z2377 u102 102) 110) u112 112)⟩,Z3353⟩,⟨⟨(R u10 Z677 10),Z5260,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u85 Z1487 85),Z6514,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u116 Z2680 116),Z3599⟩,⟨⟨Z909,Z5540,Z909,Z909⟩,⟨(R u64 Z1621 64),Z6804,(R u64 Z1621 64),(R u64 Z1621 64)⟩,Z2859,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4520,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z5954,Z1141,Z1141⟩,⟨(R (R Z2138 u44 44) u46 46),Z7108,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u65 Z447 65),(R Z4889 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z6158,Z1355,Z1355⟩,⟨Z2427,Z7559,Z2427,Z2427⟩,Z3412⟩,⟨⟨(R u16 Z732 16),Z5338,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1517,Z6561,Z1517,Z1517⟩,(R u37 Z2714 37),Z3661⟩,⟨⟨(R u91 Z971 91),Z5605,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6851,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2930 121),(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4176,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1030 116),(R Z5714 u100 100),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1878 37),Z6930,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z193 u100 100),Z4648,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 Z1190 85),Z6010,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2253 108),Z7308,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u91 Z550 91),(R Z5066 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z6362,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2563 u52 52),Z7695,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3493⟩,⟨⟨(R u16 Z793 16),Z5432,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1540,Z6720,Z1540,Z1540⟩,Z2781,Z3784⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4324,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1106,Z5747,Z1106,Z1106⟩,⟨(R u37 Z1971 37),Z6987,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z300,Z4724,Z300,Z300⟩,⟨Z1238,Z6058,Z1238,Z1238⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7357,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,(R u64 Z3282 64)⟩,⟨⟨Z647,(R Z5153 u100 100),Z647,Z647⟩,⟨(R u91 Z1426 91),Z6458,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2594,Z7846,Z2594,Z2594⟩,Z3564⟩,⟨⟨Z883,(R Z5472 u100 100),Z883,Z883⟩,⟨(R u91 Z1585 91),Z6768,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2830,Z3830⟩⟩,⟨⟨⟨Z88,Z4428,Z88,Z88⟩,⟨(R u85 Z1128 85),(R Z5847 u112 112),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112),Z7058,(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u104 Z386 104),(R Z4847 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6121,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2382,Z7513,Z2382,Z2382⟩,Z3372⟩,⟨⟨(R u10 Z688 10),Z5265,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1501,Z6525,Z1501,Z1501⟩,(R u116 Z2688 116),Z3613⟩,⟨⟨Z927,(R Z5550 u100 100),Z927,Z927⟩,⟨(R Z1654 u128 128),Z6824,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u64 Z2874 64),Z3881⟩⟩,⟨⟨⟨Z151,Z4540,Z151,Z151⟩,⟨Z1155,Z5966,Z1155,Z1155⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7116,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u10 Z471 10),Z4910,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1364 27),Z6164,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2432 u112 112),Z7638,(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3418⟩,⟨⟨Z765,Z5350,Z765,Z765⟩,⟨Z1523,Z6590,Z1523,Z1523⟩,(R u101 (R u85 Z2736 85) 101),Z3708⟩,⟨⟨(R u91 Z982 91),(R Z5636 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1735 u38 38),Z6876,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2934 121),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4224,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1035 116),Z5724,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1885 37),Z6950,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z247,(R Z4664 u112 112),Z247,Z247⟩,⟨Z1206,Z6021,Z1206,Z1206⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z7317,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z5091,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u27 Z1397 27),Z6381,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u116 Z2571 116),Z7724,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3512⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5443,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1544,Z6728,Z1544,Z1544⟩,Z2797,Z3792⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4348,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,Z5751,Z1110,Z1110⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6996,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z324 u8 8),(R (R Z4774 u8 8) u100 100),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1242,Z6082,Z1242,Z1242⟩,⟨(R u101 Z2317 101),Z7367,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u64 Z3289 64)⟩,⟨⟨(R Z668 u69 69),Z5189,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,Z6475,Z1447,Z1447⟩,(R u116 Z2623 116),Z3574⟩,⟨⟨Z896,Z5518,Z896,Z896⟩,⟨(R u91 Z1592 91),Z6776,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2837,Z3840⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4460,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R Z5851 u112 112),Z1133,Z1133⟩,⟨(R u57 Z2067 57),Z7083,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u104 Z395 104),(R Z4853 u8 8),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6126,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,Z7522,Z2392,Z2392⟩,Z3378⟩,⟨⟨(R u110 Z717 110),(R Z5294 u112 112),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1505,Z6535,Z1505,Z1505⟩,(R u116 (R Z2696 u100 100) 116),Z3635⟩,⟨⟨Z933,Z5584,Z933,Z933⟩,⟨(R (R Z1658 u80 80) u128 128),Z6830,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u104 Z2895 104),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4564 u100 100) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1167,Z5975,Z1167,Z1167⟩,⟨Z2170,Z7125,Z2170,Z2170⟩,(R Z3206 u128 128)⟩,⟨⟨(R u10 Z481 10),Z4937,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1379 91),Z6246,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2490 57),Z7647,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3445⟩,⟨⟨(R Z772 u80 80),Z5370,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1527,Z6596,Z1527,Z1527⟩,(R u101 (R u85 Z2745 85) 101),Z3750⟩,⟨⟨Z1000,(R Z5656 u112 112),Z1000,Z1000⟩,⟨(R (R Z1760 u100 100) u102 102),Z6889,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u121 Z2940 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4273 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1083 85),(R Z5735 u112 112),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1896 101),Z6971,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z272 u38 38),Z4684,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1225 u8 8),Z6032,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2276,Z7334,Z2276,Z2276⟩,(R u64 Z3274 64)⟩,⟨⟨(R u108 Z611 108),Z5115,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1402 27),Z6392,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u116 Z2579 116),Z7738,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3540⟩,⟨⟨(R u1 Z833 1),Z5455,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1553,Z6736,Z1553,Z1553⟩,(R Z2804 u102 102),Z3814⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4368,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5771 u100 100) u112 112),Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z7006,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R Z347 u69 69),(R (R Z4806 u8 8) u112 112),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1247,Z6093,Z1247,Z1247⟩,⟨(R u110 Z2362 110),Z7395,(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3339⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z5236,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R Z1473 u21 21),Z6485,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u116 Z2674 116),Z3591⟩,⟨⟨Z905,Z5530,Z905,Z905⟩,⟨Z1606,Z6796,Z1606,Z1606⟩,Z2850,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4488 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,Z5872,Z1137,Z1137⟩,⟨Z2112,Z7090,Z2112,Z2112⟩,Z3158⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4864 u8 8) u100 100),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1344,Z6134,Z1344,Z1344⟩,⟨Z2407,Z7534,Z2407,Z2407⟩,Z3385⟩,⟨⟨(R u16 Z726 16),(R Z5317 u100 100),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1511,Z6557,Z1511,Z1511⟩,Z2700,Z3642⟩,⟨⟨(R u27 Z945 27),(R Z5598 u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6839,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u116 (R u104 Z2904 104) 116),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z173,(R Z4588 u100 100),Z173,Z173⟩,⟨(R u85 Z1175 85),Z5983,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2198 108),Z7134,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u27 Z518 27),Z4968,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z6282,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2519 121),Z7657,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3469⟩,⟨⟨(R u16 Z778 16),(R Z5381 u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1532,Z6684,Z1532,Z1532⟩,Z2766,Z3756⟩,⟨⟨(R Z1012 u52 52),(R Z5671 u100 100),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1787,Z6896,Z1787,Z1787⟩,(R u121 Z2944 121),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4144,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,(R (R Z5710 u100 100) u112 112),Z1027,Z1027⟩,⟨(R Z1814 u100 100),Z6922,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z190 u100 100),Z4620,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u85 Z1187 85),Z5992,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2211,Z7164,Z2211,Z2211⟩,(R Z3262 u128 128)⟩,⟨⟨(R u91 Z544 91),(R Z5020 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z6356,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2547,Z7688,Z2547,Z2547⟩,Z3488⟩,⟨⟨(R u16 Z787 16),Z5414,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1537,Z6715,Z1537,Z1537⟩,(R Z2777 u38 38),Z3776⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4308,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5742,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1958,Z6980,Z1958,Z1958⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4712,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1232,Z6054,Z1232,Z1232⟩,⟨(R Z2299 u46 46),Z7350,(R Z2299 u46 46),(R Z2299 u46 46)⟩,(R u64 Z3279 64)⟩,⟨⟨Z640,(R Z5141 u112 112),Z640,Z640⟩,⟨(R u91 Z1423 91),Z6452,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2584,Z7788,Z2584,Z2584⟩,Z3550⟩,⟨⟨(R u65 Z866 65),Z5463,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1572 27),Z6746,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2824,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4404,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1125 85),(R Z5785 u100 100),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2000 101),Z7054,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z382,(R Z4838 u8 8),Z382,Z382⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6113,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u110 (R Z2379 u102 102) 110) u112 112),Z7509,(R (R u110 (R Z2379 u102 102) 110) u112 112),(R (R u110 (R Z2379 u102 102) 110) u112 112)⟩,Z3355⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z5261 u112 112),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u85 Z1493 85),Z6516,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u116 Z2682 116),Z3602⟩,⟨⟨Z910,Z5541,Z910,Z910⟩,⟨(R u64 (R u16 Z1622 16) 64),Z6818,(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,(R u64 Z2861 64),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4528 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,Z5956,Z1147,Z1147⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7109,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u65 Z450 65),(R Z4891 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1356 u74 74),Z6161,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2429 u112 112),Z7564,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3413⟩,⟨⟨(R u16 Z733 16),Z5339,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1518,Z6562,Z1518,Z1518⟩,(R u101 Z2729 101),Z3663⟩,⟨⟨(R u91 Z977 91),Z5607,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z6853,Z1712,Z1712⟩,(R u121 Z2931 121),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4180,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1031 116),(R Z5716 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1879 37),Z6947,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4652 u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1199,Z6012,Z1199,Z1199⟩,⟨(R u108 Z2259 108),Z7309,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u91 Z554 91),Z5077,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z6364,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2565 u52 52),Z7700,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3495⟩,⟨⟨(R u16 Z796 16),(R Z5436 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1541,Z6721,Z1541,Z1541⟩,Z2788,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5748,Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z6989,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z321 u8 8),Z4728,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1239,Z6062,Z1239,Z1239⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7359,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,(R u64 Z3283 64)⟩,⟨⟨Z650,(R Z5156 u100 100),Z650,Z650⟩,⟨(R u91 Z1427 91),Z6460,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2606,Z3568⟩,⟨⟨Z884,(R Z5493 u112 112),Z884,Z884⟩,⟨(R u91 Z1586 91),Z6769,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2831,Z3835⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4444 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1129 85),(R Z5848 u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),Z7059,(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u104 Z389 104),(R (R Z4849 u8 8) u100 100),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6122,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2383,Z7517,Z2383,Z2383⟩,Z3373⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨Z1502,Z6526,Z1502,Z1502⟩,(R u116 Z2691 116),Z3620⟩,⟨⟨Z930,(R Z5568 u112 112),Z930,Z930⟩,⟨(R (R Z1655 u80 80) u128 128),Z6826,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u104 Z2888 104),Z3890⟩⟩,⟨⟨⟨Z161,Z4544,Z161,Z161⟩,⟨Z1156,Z5968,Z1156,Z1156⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7118,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3202⟩,⟨⟨(R u10 Z475 10),(R Z4914 u112 112),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1368 27),Z6237,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2433 u112 112),Z7640,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3425⟩,⟨⟨Z768,Z5352,Z768,Z768⟩,⟨Z1524,Z6591,Z1524,Z1524⟩,(R u101 Z2738 101),Z3721⟩,⟨⟨Z985,(R Z5637 u112 112),Z985,Z985⟩,⟨Z1736,Z6881,Z1736,Z1736⟩,(R u121 Z2935 121),(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4228 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1036,(R Z5732 u112 112),Z1036,Z1036⟩,⟨(R (R u37 Z1888 37) u38 38),Z6954,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4668 u112 112),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1214,Z6022,Z1214,Z1214⟩,⟨(R (R u108 Z2272 108) u112 112),Z7318,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u16 (R u10 Z576 10) 16),(R Z5095 u112 112),(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u27 Z1398 27),Z6382,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2573,Z7725,Z2573,Z2573⟩,Z3515⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5447 u112 112),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1545,Z6729,Z1545,Z1545⟩,(R Z2800 u102 102),Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4356,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z5752,Z1111,Z1111⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6998,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z326,(R (R Z4777 u8 8) u112 112),Z326,Z326⟩,⟨Z1243,Z6084,Z1243,Z1243⟩,⟨(R u101 Z2320 101),Z7368,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3317⟩,⟨⟨(R Z669 u69 69),Z5191,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1450,Z6476,Z1450,Z1450⟩,(R u116 Z2626 116),Z3575⟩,⟨⟨Z898,Z5519,Z898,Z898⟩,⟨(R u91 Z1596 91),Z6777,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2839,Z3841⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4464,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R Z5852 u112 112),Z1134,Z1134⟩,⟨(R u57 Z2070 57),Z7084,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u104 Z398 104),(R Z4854 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1307,Z6128,Z1307,Z1307⟩,⟨Z2401,Z7526,Z2401,Z2401⟩,Z3380⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z5297 u112 112),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1506,Z6549,Z1506,Z1506⟩,(R u116 (R Z2697 u100 100) 116),Z3637⟩,⟨⟨Z934,Z5587,Z934,Z934⟩,⟨Z1659,Z6834,Z1659,Z1659⟩,(R u116 (R u104 Z2897 104) 116),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4576 u100 100),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1168,Z5976,Z1168,Z1168⟩,⟨Z2188,Z7126,Z2188,Z2188⟩,Z3211⟩,⟨⟨(R u10 Z482 10),Z4953,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1380 91),Z6249,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u57 Z2497 57),Z7649,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3446⟩,⟨⟨(R Z773 u80 80),Z5371,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1528,Z6678,Z1528,Z1528⟩,(R u101 (R u85 Z2746 85) 101),Z3752⟩,⟨⟨Z1001,Z5659,Z1001,Z1001⟩,⟨(R (R Z1761 u100 100) u102 102),Z6890,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u121 Z2941 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4280,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1086 85),(R Z5736 u112 112),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u101 Z1898 101),Z6972,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z284,Z4688,Z284,Z284⟩,⟨(R Z1226 u8 8),Z6038,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z2287 37),Z7338,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u64 Z3275 64)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5116,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u27 Z1403 27),Z6393,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u116 Z2580 116),Z7739,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3545⟩,⟨⟨(R u1 Z840 1),(R Z5457 u112 112),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1558 27),Z6737,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2805 u102 102),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4380,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R (R Z5773 u100 100) u112 112),Z1115,Z1115⟩,⟨(R u101 Z1996 101),Z7007,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z348 u69 69),(R Z4820 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1249,Z6094,Z1249,Z1249⟩,⟨(R u110 Z2365 110),Z7501,(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3341⟩,⟨⟨(R u16 Z673 16),Z5247,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u85 Z1475 85),Z6486,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u116 Z2675 116),Z3593⟩,⟨⟨Z906,(R Z5532 u100 100),Z906,Z906⟩,⟨(R u16 Z1609 16),Z6797,(R u16 Z1609 16),(R u16 Z1609 16)⟩,Z2855,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4508,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5890,Z1138,Z1138⟩,⟨Z2117,Z7092,Z2117,Z2117⟩,(R u64 Z3160 64)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4867 u8 8) u100 100),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1348,Z6136,Z1348,Z1348⟩,⟨Z2408,Z7536,Z2408,Z2408⟩,Z3386⟩,⟨⟨(R u16 Z728 16),Z5329,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1512,Z6558,Z1512,Z1512⟩,(R u37 Z2703 37),Z3645⟩,⟨⟨(R u27 Z951 27),Z5599,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6843,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2923 57),(R (R Z4012 u8 8) u100 100)⟩⟩,⟨⟨⟨Z178,(R Z4596 u112 112),Z178,Z178⟩,⟨(R u85 Z1176 85),Z5984,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2200 108),Z7135,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3251⟩,⟨⟨(R u27 Z522 27),(R Z4972 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z6285,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2525 121),Z7658,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3470⟩,⟨⟨(R u16 Z780 16),(R Z5397 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1533,Z6701,Z1533,Z1533⟩,Z2768,Z3757⟩,⟨⟨(R Z1013 u52 52),(R Z5691 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1788,Z6898,Z1788,Z1788⟩,(R u121 Z2945 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1028 116),(R Z5712 u100 100),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1822,Z6927,Z1822,Z1822⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z191 u100 100),(R Z4624 u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1188 85),Z5993,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2222,Z7165,Z2222,Z2222⟩,Z3263⟩,⟨⟨(R u91 Z546 91),(R Z5041 u112 112),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z6357,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2558,Z7692,Z2558,Z2558⟩,Z3489⟩,⟨⟨(R u16 Z789 16),Z5416,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1538,Z6717,Z1538,Z1538⟩,(R Z2778 u38 38),Z3780⟩⟩,⟨⟨⟨Z35,Z4312,Z35,Z35⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5744,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z6982,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4716,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1235,Z6055,Z1235,Z1235⟩,⟨(R u110 (R u101 Z2304 101) 110),Z7351,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,(R u64 Z3280 64)⟩,⟨⟨Z642,Z5142,Z642,Z642⟩,⟨(R u91 Z1424 91),Z6454,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2585,Z7789,Z2585,Z2585⟩,Z3551⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5469 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1580 91),Z6765,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2827,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4408,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1126 85),(R Z5787 u100 100),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 Z2047 104),Z7056,(R u104 Z2047 104),(R u104 Z2047 104)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u104 Z383 104),(R (R Z4842 u8 8) u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6114,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z7510,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,Z3357⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z5262,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1496,Z6522,Z1496,Z1496⟩,(R u116 Z2684 116),Z3603⟩,⟨⟨Z921,(R (R Z5544 u100 100) u112 112),Z921,Z921⟩,⟨(R u64 (R u16 Z1626 16) 64),Z6819,(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,Z2863,Z3875⟩⟩,⟨⟨⟨Z139,Z4532,Z139,Z139⟩,⟨Z1148,Z5958,Z1148,Z1148⟩,⟨(R u108 Z2145 108),Z7113,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3193⟩,⟨⟨(R Z455 u74 74),(R Z4893 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1357 u74 74),Z6162,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2430 u112 112),Z7633,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3415⟩,⟨⟨(R u16 Z734 16),Z5340,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1521,Z6583,Z1521,Z1521⟩,(R u101 Z2732 101),Z3668⟩,⟨⟨(R u91 Z979 91),(R Z5613 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z6854,Z1726,Z1726⟩,(R u121 Z2932 121),(R Z4036 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4184,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1033 116),(R Z5718 u112 112),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1881 37),Z6948,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4656 u112 112),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1201,Z6018,Z1201,Z1201⟩,⟨(R u108 Z2265 108),Z7310,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u91 Z557 91),Z5089,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),Z6365,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u116 Z2568 116),Z7702,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3496⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5437,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1542,Z6722,Z1542,Z1542⟩,Z2790,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5749,Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z6990,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z322 u8 8),Z4732,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1240,Z6064,Z1240,Z1240⟩,⟨(R u101 Z2313 101),Z7360,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z665 u69 69),(R Z5175 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),Z6473,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2616 u52 52),Z3570⟩,⟨⟨Z885,Z5495,Z885,Z885⟩,⟨(R u91 Z1590 91),Z6770,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2833,Z3837⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4448,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1130 85),(R Z5849 u112 112),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),Z7065,(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112)⟩,(R u121 Z3138 121)⟩,⟨⟨Z391,(R Z4851 u8 8),Z391,Z391⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6124,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,Z7519,Z2388,Z2388⟩,Z3375⟩,⟨⟨(R u110 Z706 110),Z5267,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1503,Z6533,Z1503,Z1503⟩,(R u116 (R Z2694 u100 100) 116),Z3632⟩,⟨⟨Z931,Z5578,Z931,Z931⟩,⟨(R (R Z1656 u80 80) u128 128),Z6827,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u116 (R u104 Z2891 104) 116),Z3891⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4548,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1157,Z5973,Z1157,Z1157⟩,⟨(R u108 Z2157 108),Z7119,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u10 Z478 10),Z4926,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1377 27),Z6238,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2434,Z7641,Z2434,Z2434⟩,Z3441⟩,⟨⟨Z770,Z5361,Z770,Z770⟩,⟨Z1525,Z6593,Z1525,Z1525⟩,(R u101 Z2740 101),Z3724⟩,⟨⟨Z989,Z5641,Z989,Z989⟩,⟨(R Z1737 u38 38),Z6885,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2937 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1077 85),(R Z5733 u112 112),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1894 101),Z6956,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4672 u112 112),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),Z6024,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z7332,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z5099,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u27 Z1399 27),Z6384,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2574,Z7730,Z2574,Z2574⟩,Z3538⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5451,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1546,Z6732,Z1546,Z1546⟩,(R Z2802 u102 102),Z3811⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4360,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1112,(R Z5760 u100 100),Z1112,Z1112⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6999,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,Z3052⟩,⟨⟨Z331,(R Z4788 u8 8),Z331,Z331⟩,⟨Z1244,Z6090,Z1244,Z1244⟩,⟨(R u101 Z2322 101),Z7389,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3321⟩,⟨⟨(R Z670 u69 69),Z5193,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1457,Z6482,Z1457,Z1457⟩,(R u116 Z2630 116),Z3577⟩,⟨⟨Z901,Z5521,Z901,Z901⟩,⟨(R u91 Z1597 91),Z6794,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2840,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4468,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1135,Z5870,Z1135,Z1135⟩,⟨(R u121 Z2093 121),Z7085,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z400 u80 80),(R Z4857 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u10 Z1324 10),Z6130,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2404,Z7528,Z2404,Z2404⟩,Z3382⟩,⟨⟨Z724,Z5314,Z724,Z724⟩,⟨Z1507,Z6550,Z1507,Z1507⟩,(R u116 (R Z2698 u100 100) 116),Z3639⟩,⟨⟨Z935,(R Z5591 u112 112),Z935,Z935⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6836,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2898 116),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4580 u100 100),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1170 u21 21),Z5981,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2193 u44 44),Z7128,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u64 Z3214 64)⟩,⟨⟨(R u10 Z484 10),Z4955,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1381 91),Z6254,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2511,Z7650,Z2511,Z2511⟩,Z3447⟩,⟨⟨(R Z774 u80 80),Z5372,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1529,Z6682,Z1529,Z1529⟩,Z2753,Z3754⟩,⟨⟨Z1006,Z5660,Z1006,Z1006⟩,⟨Z1765,Z6891,Z1765,Z1765⟩,(R u121 Z2942 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4288 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5737 u112 112),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z6973,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z285,Z4692,Z285,Z285⟩,⟨(R Z1227 u8 8),Z6040,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2290 37),Z7340,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u64 Z3276 64)⟩,⟨⟨Z618,Z5127,Z618,Z618⟩,⟨(R u27 Z1404 27),Z6394,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u116 Z2581 116),Z7760,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3546⟩,⟨⟨(R Z852 u21 21),Z5458,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1564 27),Z6738,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2806,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1122 85),(R Z5778 u100 100),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1997 101),Z7028,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3105⟩,⟨⟨(R Z349 u69 69),(R Z4827 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1250,Z6096,Z1250,Z1250⟩,⟨(R u110 Z2374 110),Z7502,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3351⟩,⟨⟨(R u16 Z674 16),(R Z5258 u100 100),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u85 Z1481 85),Z6488,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u116 Z2677 116),Z3594⟩,⟨⟨Z907,(R Z5535 u112 112),Z907,Z907⟩,⟨Z1617,Z6801,Z1617,Z1617⟩,Z2856,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5910,Z1139,Z1139⟩,⟨(R u10 Z2126 10),Z7093,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4887 u8 8) u112 112),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1351,Z6150,Z1351,Z1351⟩,⟨Z2420,Z7537,Z2420,Z2420⟩,Z3388⟩,⟨⟨(R u16 Z729 16),(R Z5333 u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1513,Z6559,Z1513,Z1513⟩,(R u37 Z2706 37),Z3653⟩,⟨⟨(R u27 Z954 27),(R Z5601 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6845,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2926 57),(R Z4016 u8 8)⟩⟩,⟨⟨⟨Z179,Z4608,Z179,Z179⟩,⟨(R u85 Z1177 85),Z5985,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2201 108),Z7140,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u27 Z531 27),Z4978,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z6286,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2532 121),Z7679,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3472⟩,⟨⟨(R u16 Z781 16),(R Z5402 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1534,Z6702,Z1534,Z1534⟩,Z2771,Z3763⟩,⟨⟨(R Z1014 u52 52),Z5696,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1791,Z6899,Z1791,Z1791⟩,Z2946,Z4120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25817 ok25817)
