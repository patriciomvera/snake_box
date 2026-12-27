import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s34170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 891816092124102716) (lf 57349)) (node (lf 125906229436579) (lf 900827140340645946) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441187619047702584) (lf 9372026958916594040896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16711983273) (lf 1071953477465128968) (lf 16711983273) (lf 16711983273))) (node (node (lf 9740205143286557491204) (lf 13087653934) (lf 999907977518104646) (lf 9740205143286557491204)) (node (lf 103915728511141) (lf 1144030866671910996) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679499) (lf 738668407637180430) (lf 1679499) (lf 1679499)) (node (lf 132507057660081) (lf 891809492638416908) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 117658348077086) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038151) (lf 1071955128611618852) (lf 14967038151) (lf 14967038151)) (node (lf 17114816699) (lf 7674692289463813898254) (lf 17114816699) (lf 17114816699))) (node (node (lf 86322065875085) (lf 878297596391964716) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026805) (lf 7379472334386467536924) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 114361222824016) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 8781650059574266019860) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3244381) (lf 108863463358534) (lf 1204363)) (node (lf 11745435815) (lf 900827140743299136) (lf 11745435815) (lf 11745435815)) (node (lf 1459212463588810756) (lf 135802974158899) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1941613) (lf 8707754990291166740488) (lf 1941613) (lf 1941613))) (node (node (lf 147337511141389) (lf 15302418532) (lf 147337511141389) (lf 147337511141389)) (node (lf 3154436111) (lf 1080987065200279648) (lf 3154436111) (lf 3154436111)) (node (lf 909393) (lf 1071955127135223822) (lf 909393) (lf 909393)) (node (lf 1859763) (lf 8191246158425383026700) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 878294296917508126) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123072213014) (lf 138550143057966) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239497) (lf 130853897633902) (lf 15101239497) (lf 15101239497)) (node (lf 139105000063164) (lf 8707800029585975410702) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14966579351) (lf 1080971124496269356) (lf 14966579351) (lf 14966579351)) (node (lf 68723570745373) (lf 9371954881531346681884) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 7674476113383164837896) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 7305757414586021543962) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3260781) (lf 882808889648119868) (lf 4630683653)) (node (lf 97318121824393) (lf 1135014321366990912) (lf 97318121824393) (lf 97318121824393)) (node (lf 963880284776317062) (lf 1112497968739041288) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8855504637150434525356) (lf 7305550241306580729868) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 810731505138958360) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 1144039662764933220) (lf 97318524526761) (lf 97318524526761)) (node (lf 131955422757064) (lf 1112518860265586708) (lf 131955422757064) (lf 131955422757064)) (node (lf 16712114389) (lf 7674512145478718750734) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268876937) (lf 1080950781316562974) (lf 10268876937) (lf 10268876937)) (node (lf 3825639465) (lf 131954281152576) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 1112497972765573188) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841345) (lf 6936714443421567451156) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15100780697) (lf 1035923581135798318) (lf 15100780697) (lf 15100780697)) (node (lf 139101174472877) (lf 7084360466799689891884) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 5682263782215928414216) (lf 15906676933) (lf 15906676933)) (node (lf 3375401) (lf 936833393478991898) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 8707755023276515573828) (lf 4764803079)) (node (lf 1342104577880981538) (lf 1144024265844047944) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1646791) (lf 846775145632071692) (lf 1646791) (lf 1646791)) (node (lf 1144046262788341934) (lf 6936669403027247153164) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 46732801187861) (lf 1116976279800709144) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 1144052853146370172) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1062947928685772826) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023639) (lf 6936714440123032567822) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 954855489308098600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 136354475212896) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 1062958375723958342) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926084087873) (lf 8191201126827155750932) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1017911383462019235) (lf 963869285632622644) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 8264979113515059462196) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 8781343808202534502408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473719) (lf 7305793448880598712356) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286727) (lf 3211591) (lf 1071960077219250236) (lf 286727)) (node (lf 125906229502117) (lf 1008913531397734458) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 8855446071655795523656) (lf 12953575601) (lf 12953575601)) (node (lf 16711753897) (lf 7674692286165279014920) (lf 16711753897) (lf 16711753897))) (node (node (lf 756688309476966532) (lf 13087752250) (lf 8707863116264642429008) (lf 756688309476966532)) (node (lf 130304812916909) (lf 1026938375871692886) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 98418103009294) (lf 1794187) (lf 1794187)) (node (lf 958515) (lf 1071953477733564428) (lf 958515) (lf 958515))) (node (node (lf 2080579607) (lf 1008913529384468508) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 102265856147496) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 107764153450564) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 846754803861651470) (lf 2072701) (lf 2072701))) (node (node (lf 12684861581) (lf 864785695783780396) (lf 12684861581) (lf 12684861581)) (node (lf 33539064504349) (lf 7379562406379015110684) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838161) (lf 1071978769118249054) (lf 8657838161) (lf 8657838161)) (node (lf 3195149) (lf 7674584209669826576410) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3318163) (lf 114361021497424) (lf 1597587)) (node (lf 11745419399) (lf 963877535526600768) (lf 11745419399) (lf 11745419399)) (node (lf 125908377182341) (lf 639585917299965960) (lf 125908377182341) (lf 125908377182341)) (node (lf 1639378441600868452) (lf 8707800026287440527368) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 918828891447050372) (lf 16107724912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221927) (lf 1135030260728823904) (lf 131403519221927) (lf 131403519221927)) (node (lf 581647) (lf 738671706172063764) (lf 581647) (lf 581647)) (node (lf 8389599349) (lf 8191291194421656813580) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428896601853558792) (lf 810734803673841694) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515671) (lf 116560312827956) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 16577331328) (lf 14295834777) (lf 14295834777)) (node (lf 70927023726687) (lf 8781650056275731136526) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606218076311) (lf 1135014320024813612) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187765) (lf 6641602572536254922782) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162274341) (lf 5460875831733246869512) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522841) (lf 846761400931418138) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 891816088902877244) (lf 11074084997)) (node (lf 97318121808009) (lf 954873085252239432) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 999873890375589896) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 639588121490604044) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 900803497686532120) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 1144040758518464614) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 806234503587856410) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 666610818766503950) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 1144001176099864606) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 123158724870216) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 1112511166905303108) (lf 16846119067) (lf 16846119067)) (node (lf 70927023743073) (lf 8781388850795878055956) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123155906789528) (lf 1116999921649516590) (lf 123155906789528) (lf 123155906789528)) (node (lf 139100905971869) (lf 7084387488397454164012) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369543845) (lf 7305577260705321746440) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 882802294994272292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3211649) (lf 8707800059272789360708) (lf 11208302727)) (node (lf 163831125229602) (lf 1008922877850550356) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027399365) (lf 1112497969007476748) (lf 14027399365) (lf 14027399365)) (node (lf 62129856946257) (lf 8191048000041778364428) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980840616371454885892) (lf 1143997877564981272) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417811) (lf 92369446043676) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 846766893926080548) (lf 16443416773) (lf 16443416773)) (node (lf 2040053) (lf 8707601871202370748430) (lf 2040053) (lf 2040053))) (node (node (lf 33537051025429) (lf 1008913530189774888) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124059) (lf 136355548954736) (lf 4094124059) (lf 4094124059)) (node (lf 69825364418591) (lf 108863664685126) (lf 69825364418591) (lf 69825364418591)) (node (lf 3252619) (lf 7674728321559367811092) (lf 3252619) (lf 3252619))) (node (node (lf 55528894275619) (lf 1026927929504596020) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341855) (lf 8855337974269622157364) (lf 8523341855) (lf 8523341855)) (node (lf 15504023753) (lf 7231862342004387381256) (lf 15504023753) (lf 15504023753)) (node (lf 3506491) (lf 8781532974780047196196) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 999906881227702340) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1080971125435793466) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526449) (lf 9150666047623862812768) (lf 12953526449) (lf 12953526449)) (node (lf 1117019166727536808) (lf 7305793433487435923464) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 900812294652502150) (lf 13423370312) (lf 1062963869859545168) (lf 900812294652502150)) (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 891811142040076302) (lf 15906513101) (lf 15906513101)) (node (lf 2056437) (lf 7674692288364302270476) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 1080971123422527516) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 109962706092076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 135802975027270) (lf 16711868629) (lf 16711868629)) (node (lf 70926889492541) (lf 8781532962685419290638) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882915343) (lf 954870334929666092) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 7822320292945868685340) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321425) (lf 130853897240686) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 882802294323183642) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3391845) (lf 1071986465498316908) (lf 872488965)) (node (lf 1384489) (lf 1026927930309902400) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 693629112828510216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788193594314358828) (lf 8781650052977196253192) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2080497671) (lf 16913031292) (lf 2080497671) (lf 2080497671)) (node (lf 131403384938639) (lf 1035953267949748324) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 882803943187972116) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 8707863078881247084556) (lf 8389566565) (lf 8389566565))) (node (node (lf 84122774184073) (lf 900806796221415454) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466519) (lf 105565599039546) (lf 1466519) (lf 1466519)) (node (lf 16711950489) (lf 936852081955274803) (lf 16711950489) (lf 16711950489)) (node (lf 140203773386943) (lf 6051225691885624573972) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191210140077751713934) (lf 878304193596047406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665325) (lf 9371720695450234617886) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604253569890156580) (lf 6936615357632695353352) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293467) (lf 7674737332057157451802) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 936852085176664124) (lf 13221601413)) (node (lf 11342749833) (lf 1026930679290298440) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 1071955126732570632) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 6936642381429482881036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 963853892469833752) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 1135039056821846128) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698602707) (lf 846761396367941658) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040562678857908) (lf 7231817309306648477710) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1270046982634954770) (lf 783718703467708456) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8120639513) (lf 139651399532616) (lf 8120639513) (lf 8120639513)) (node (lf 8389402653) (lf 1112519962998456388) (lf 8389402653) (lf 8389402653)) (node (lf 70926889590881) (lf 936845489449074708) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123158188490904) (lf 1144021519413788718) (lf 123158188490904) (lf 123158188490904)) (node (lf 9298023808194401697948) (lf 9298023798844391161900) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 8781316786604770230280) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 1062946280089419812) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 999906878006476868) (lf 13355835527)) (node (lf 7315234853) (lf 1035944475614822484) (lf 7315234853) (lf 7315234853)) (node (lf 13490495625) (lf 1062947927746248716) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 6936714439023520940044) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339658901) (lf 774704907143184412) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466515) (lf 105563585773596) (lf 1466515) (lf 1466515)) (node (lf 1098995421161226388) (lf 891811143516471332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523849851) (lf 882802293517877262) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093878299) (lf 1035935127954047016) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 139654620758136) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 999913474472263760) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326211) (lf 7674737328758622568468) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 1116991672963498036) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 9372026952319524274228) (lf 17114341567) (lf 17114341567)) (node (lf 16175128745) (lf 8707601867903835865096) (lf 16175128745) (lf 16175128745)) (node (lf 3350935) (lf 8781541981979301953572) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 936857585956028486) (lf 1138823)) (node (lf 1368103) (lf 1135014320964337722) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 135799215906830) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 8781532959386884407304) (lf 15906726115) (lf 15906726115))) (node (node (lf 1269899) (lf 14362894422) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 1026943869671735392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 1112503466699915278) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 7674728317161321299980) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 1135014318951071772) (lf 14429708439) (lf 14429708439)) (node (lf 466995) (lf 131952938975276) (lf 466995) (lf 466995)) (node (lf 15101255833) (lf 135804585640030) (lf 15101255833) (lf 15101255833)) (node (lf 139104664527037) (lf 8707754993589701623822) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671579279) (lf 1026915282369413164) (lf 10671579279) (lf 10671579279)) (node (lf 68723839311917) (lf 9371846795140289593372) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504023779) (lf 792710509358055432) (lf 15504023779) (lf 15504023779)) (node (lf 3277077) (lf 1062946279418331162) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 7674728343549600366652) (lf 1409392645)) (node (lf 1333096278779019272) (lf 1080971125838446656) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 56630687899719) (lf 846775145363636232) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127590573) (lf 1071931486695702536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86871016292486) (lf 756688309610414104) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071953480082833550) (lf 1117018061242564708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62128917192777) (lf 936847138716516372) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564533) (lf 792714907807285262) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268876937) (lf 1008913529518686238) (lf 10268876937) (lf 10268876937)) (node (lf 1368215) (lf 131953878499386) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 1062952878165819452) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1148553160883421374) (lf 7674539170375017906196) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12953313433) (lf 954870335063883822) (lf 12953313433) (lf 12953313433)) (node (lf 106115557138605) (lf 6641611587432091074604) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789605) (lf 8190993954647226564616) (lf 15369789605) (lf 15369789605)) (node (lf 3178789) (lf 891797397205205018) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 1062952874743267388) (lf 7231862348606289805445)) (node (lf 12416524425) (lf 1117002668079775816) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 806229005090111500) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452463) (lf 8707529812508821061644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46730922074131) (lf 1026927927625547800) (lf 46730922074131) (lf 46730922074131)) (node (lf 1080961229026328744) (lf 1135043454868357240) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1744981) (lf 936833390257528858) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 8707556835206096961550) (lf 974935) (lf 974935))) (node (node (lf 102814874558611) (lf 837761898996252712) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 138552827412566) (lf 16711622837) (lf 16711622837)) (node (lf 191323345518620) (lf 936857582130823238) (lf 191323345518620) (lf 191323345518620)) (node (lf 70926889394241) (lf 96766956404756) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 319523) (lf 878307492533633076) (lf 319523) (lf 319523)) (node (lf 4362592315) (lf 9150620983040286703660) (lf 4362592315) (lf 4362592315)) (node (lf 15504007367) (lf 7231817306008113594376) (lf 15504007367) (lf 15504007367)) (node (lf 3522869) (lf 7674692301558441803812) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 13087604776) (lf 8781587036667273412678) (lf 1122313)) (node (lf 33538124849165) (lf 1117009268907638868) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646729) (lf 666610813599121422) (lf 1646729) (lf 1646729)) (node (lf 16175194289) (lf 8781388846397831544844) (lf 16175194289) (lf 16175194289))) (node (node (lf 6641530511650192507012) (lf 864776899690758172) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 136349911810076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248573974) (lf 999897534573559844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 1062946278613024782) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878285) (lf 1134999474403246120) (lf 4093878285) (lf 4093878285)) (node (lf 9224227824150620029082) (lf 8264979098121896673304) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973726) (lf 1071971067906097203) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3514795) (lf 8191291198819703324692) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 1144013270727770164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 8855446067257749012544) (lf 12819226783) (lf 12819226783)) (node (lf 16712081637) (lf 891809492369981448) (lf 16712081637) (lf 16712081637)) (node (lf 3547567) (lf 936838891037130788) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 936852088397889596) (lf 155653)) (node (lf 99517413531813) (lf 954870335869190202) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441222253865320504) (lf 9372062987713613070400) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16712081609) (lf 96766151098376) (lf 16712081609) (lf 16712081609))) (node (node (lf 9740205152082650513412) (lf 12080734260) (lf 8781713137456840015942) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 1008923973604081750) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794243) (lf 806234502782550030) (lf 1794243) (lf 1794243)) (node (lf 16174948529) (lf 936845488912203788) (lf 16174948529) (lf 16174948529))) (node (node (lf 7822230220957885309060) (lf 963856091493089308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 103365904662579) (lf 14967038103) (lf 14967038103)) (node (lf 16846250171) (lf 8191201123528620867598) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 810742500255236140) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026797) (lf 8855211860285916020764) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338129) (lf 135803645722704) (lf 6510338129) (lf 6510338129)) (node (lf 3227913) (lf 8781713109969049321492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3277149) (lf 999913478297469008) (lf 1335435)) (node (lf 15503532199) (lf 954868683447631936) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259681832964) (lf 114361222750288) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 68727060930661) (lf 8781541966586139164680) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206988891270258692) (lf 15436177510) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4228243471) (lf 1080987068958376032) (lf 4228243471) (lf 4228243471)) (node (lf 663567) (lf 98415821193230) (lf 663567) (lf 663567)) (node (lf 1728691) (lf 8707754992490189996044) (lf 1728691) (lf 1728691))) (node (node (lf 31337759285257) (lf 774706006654812190) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515699) (lf 102266661453876) (lf 1515699) (lf 1515699)) (node (lf 16711950549) (lf 11812208691) (lf 16711950549) (lf 16711950549)) (node (lf 1139548161054703804) (lf 8781587005880947834894) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12819095695) (lf 1116987274916986924) (lf 12819095695) (lf 12819095695)) (node (lf 95509714830349899919622172) (lf 9150666010240467468316) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930162520133) (lf 8190984947447971807240) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424537) (lf 7674692296060883664922) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 7674737350748855124028) (lf 4630814725)) (node (lf 11879653543) (lf 1144019867797536832) (lf 11879653543) (lf 11879653543)) (node (lf 1035937878814244998) (lf 936823494652878856) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298240007368015970476) (lf 7674485122781442850828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1812111379) (lf 878300893584719896) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1080990367493259366) (lf 106114751783085) (lf 106114751783085)) (node (lf 131956429430988) (lf 1071938082557026324) (lf 131956429430988) (lf 131956429430988)) (node (lf 16712114357) (lf 8191020979543525720078) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393353) (lf 1080971123556745246) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 136352327729216) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 936856486645727300) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808625) (lf 7231862348601457147924) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15101075613) (lf 1080959577409585198) (lf 15101075613) (lf 15101075613)) (node (lf 139101174472861) (lf 8412526040109193527340) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 792714907404632072) (lf 15906676901) (lf 15906676901)) (node (lf 3408169) (lf 8781650062872800903194) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 8781541999571487998020) (lf 4764852231)) (node (lf 163830319906850) (lf 1144024269602144328) (lf 163830319906850) (lf 163830319906850)) (node (lf 13490512009) (lf 882803942651101196) (lf 13490512009) (lf 13490512009)) (node (lf 1144045712696983726) (lf 7231817308207136849932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83417800140907063963435012) (lf 1116999920173121560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434227) (lf 1144052856904466556) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 1071941381091909658) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 7305649321597894688782) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 138553498501216) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 1071965570347876403) (lf 53332690001951) (lf 53332690001951)) (node (lf 116061638510497148659695712) (lf 8781496937186935144468) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1351717) (lf 1008905281906409524) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 8412553066105004310580) (lf 4228341791) (lf 4228341791)) (node (lf 9076870067985174806694) (lf 693629117995892744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506487) (lf 7674728330355460833316) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 103365905219644) (lf 286739)) (node (lf 125906229436549) (lf 1026927929907249210) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 9298167929425630068808) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117024664420122824) (lf 8191201120230085984264) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 900803497552822404) (lf 12886040640) (lf 8781650092559614853200) (lf 900803497552822404)) (node (lf 130304007577741) (lf 1080981567642140758) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925259) (lf 846754799298174990) (lf 1925259) (lf 1925259)) (node (lf 811059) (lf 96766419533836) (lf 811059) (lf 811059))) (node (node (lf 5838675991) (lf 1026906486276390940) (lf 5838675991) (lf 5838675991)) (node (lf 134702859460757) (lf 98967589650476) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 135802840809540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615725) (lf 7305793436785970806798) (lf 8389615725) (lf 8389615725))) (node (node (lf 103914386137229) (lf 878307491996762156) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860085) (lf 8265006121918684200988) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088922192) (lf 122057804218462) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3244301) (lf 8191093043734633545754) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1062971569662165086) (lf 1597603)) (node (lf 15503581351) (lf 1008911878976176192) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 806222407751811080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639371844329701420) (lf 8781587002582412951560) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 918828892453707914) (lf 16644137080) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015240155279) (lf 1135030264486920288) (lf 105015240155279) (lf 105015240155279)) (node (lf 909407) (lf 806234503185203220) (lf 909407) (lf 909407)) (node (lf 8121131109) (lf 8707800028486463782924) (lf 8121131109) (lf 8121131109))) (node (node (lf 1261038683667218440) (lf 837756401438113822) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023609) (lf 123157382692916) (lf 2023609) (lf 2023609)) (node (lf 16711852185) (lf 882808893070671932) (lf 16711852185) (lf 16711852185)) (node (lf 70927023595583) (lf 999877191192526862) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 122606218076303) (lf 1144008872681259052) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 6862963501421172195358) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328208785445) (lf 5682236760618164142088) (lf 64328208785445) (lf 64328208785445)) (node (lf 3162395) (lf 7674728324857902694426) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 8191291220809935880252) (lf 13221568645)) (node (lf 11879653541) (lf 963880284506996808) (lf 11879653541) (lf 11879653541)) (node (lf 44535120453701) (lf 999897532694511624) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 5682263784414951669772) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 900827138058944536) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 1144040762276560998) (lf 132504104607919) (lf 132504104607919)) (node (lf 1522263958689046546) (lf 96767358427162) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 16443547861) (lf 6051225688587089690638) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 1144021518340046878) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 131954818023496) (lf 8120705081) (lf 8120705081)) (node (lf 1126021967331868826) (lf 1062957276212330564) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70927023743041) (lf 846773496901500948) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1008911880251736216) (lf 1135002772938129454) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 139100905906333) (lf 7379535393577343860780) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497435301) (lf 7674512142180183867400) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244331) (lf 891809494249029668) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 10201686040) (lf 8781587035567761784900) (lf 13355786375)) (node (lf 1417261) (lf 1026937272601968724) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 936847138179645452) (lf 114912455598217) (lf 114912455598217)) (node (lf 70926084202577) (lf 8781343810401557757964) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 83418980840616371656237060) (lf 1144021517937393688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482931) (lf 94568469331996) (lf 1482931) (lf 1482931)) (node (lf 14295802005) (lf 846775147242684452) (lf 14295802005) (lf 14295802005)) (node (lf 16712114361) (lf 8781388847497343172622) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946378261) (lf 1026913083346157608) (lf 1946378261) (lf 1946378261)) (node (lf 8254890043) (lf 138554572243056) (lf 8254890043) (lf 8254890043)) (node (lf 140202833862875) (lf 135802974634054) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 8191237155624174780436) (lf 3260675) (lf 3260675))) (node (node (lf 29140078370853) (lf 1035926879670681652) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 9298059832039456702516) (lf 12953575611) (lf 12953575611)) (node (lf 15504023721) (lf 7305649318299359805448) (lf 15504023721) (lf 15504023721)) (node (lf 3178813) (lf 7674737337554715590692) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1062957276011003972) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1116994971498381370) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194305118384) (lf 9372026976508780085344) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1117024664419893416) (lf 7674728314962298044424) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 900812294652502148) (lf 14228217940) (lf 1071971069114302544) (lf 900812294652502148)) (node (lf 130304812884109) (lf 1135024766928781398) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432077) (lf 1112497969141694478) (lf 14027432077) (lf 14027432077)) (node (lf 2007251) (lf 8191201122429109239820) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 1116978478823964700) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 123156845821996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150809) (lf 114361223217232) (lf 14430150809) (lf 14430150809)) (node (lf 8658067517) (lf 882783600880680974) (lf 8658067517) (lf 8658067517))) (node (node (lf 10551960982613777399830) (lf 963877534184423468) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738221977645) (lf 8265042150715703230492) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843409) (lf 5239505895649074839560) (lf 1843409) (lf 1843409)) (node (lf 3162383) (lf 891809493577941018) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 129754184286316) (lf 1409359877)) (node (lf 31338833158153) (lf 1035933476740448320) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 806229004821676040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091621) (lf 999873892657643528) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154239495) (lf 17046790270) (lf 3154239495) (lf 3154239495)) (node (lf 131404458745999) (lf 1035953271707844708) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 891794094777851924) (lf 6510223433) (lf 6510223433)) (node (lf 8389566549) (lf 8781650055176219508748) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893333) (lf 954849991749959710) (lf 10268893333) (lf 10268893333)) (node (lf 1564839) (lf 109963645616186) (lf 1564839) (lf 1564839)) (node (lf 16711753881) (lf 936852088599216188) (lf 16711753881) (lf 16711753881)) (node (lf 1148555360443678942) (lf 6936669407425293664276) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10671595673) (lf 864786795295408174) (lf 10671595673) (lf 10671595673)) (node (lf 139100906021045) (lf 8265006128515753967656) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382180388) (lf 7231763262812585050120) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3326235) (lf 8191246166121964421146) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 8707863105269526151228) (lf 11074183301)) (node (lf 101716705222793) (lf 1035937878545055816) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614661) (lf 98415418540040) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735783) (lf 7231790286609372577804) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 1008889888743620632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 1135039060579942512) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134419) (lf 882790197346467866) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 7305604285601620901902) (lf 991351) (lf 991351))) (node (node (lf 1270046982769172498) (lf 878297596123529256) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12953526453) (lf 123159530176596) (lf 12953526453) (lf 12953526453)) (node (lf 8389304349) (lf 107764153057348) (lf 8389304349) (lf 8389304349)) (node (lf 70926889590849) (lf 999895884232376340) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1335331) (lf 837768496066019380) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 8855337969871575646252) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13208400242012121219110) (lf 6051225685288554807304) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391797) (lf 1071953479344177188) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 10604339230) (lf 8781713136357328388164) (lf 13355901063)) (node (lf 4094009357) (lf 1080980468130512980) (lf 4094009357) (lf 4094009357)) (node (lf 1712329) (lf 1071933684510515212) (lf 1712329) (lf 1712329)) (node (lf 132507192107217) (lf 7231862344203410636812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525703317) (lf 878296495806578716) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 109961632350236) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 936838887815667748) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 891809492772634638) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 1080956278874701864) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528610971) (lf 6346391613663047041048) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699612319) (lf 1112511167710609488) (lf 140202699612319) (lf 140202699612319)) (node (lf 3416479) (lf 8191246162823429537812) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 1116999922052169780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 8265006138411358617658) (lf 12819325103) (lf 12819325103)) (node (lf 16711999689) (lf 8781388844198808289288) (lf 16711999689) (lf 16711999689)) (node (lf 3375425) (lf 8191291207615796346916) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 999907980739330118) (lf 1204359)) (node (lf 3154452519) (lf 1144016569262653498) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 135800021213210) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 882780302345797640) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 1026943873429831776) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062963875027648652) (lf 999897533097164814) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056403) (lf 8707745985290935238668) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 1144000076588236828) (lf 14429642887) (lf 14429642887)) (node (lf 466983) (lf 136350985551916) (lf 466983) (lf 466983)) (node (lf 16711868617) (lf 129754386006124) (lf 16711868617) (lf 16711868617)) (node (lf 139105000128748) (lf 8781541969884674048014) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12819095707) (lf 1026927928967725100) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311901) (lf 9298113862040845713436) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504007331) (lf 6936606350433440595976) (lf 15504007331) (lf 15504007331)) (node (lf 3293461) (lf 1071953478673088538) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3539303) (lf 8191237177614407335996) (lf 2483134469)) (node (lf 97318121824421) (lf 1116998270033264704) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504451858438) (lf 882803942382665736) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 139104127393965) (lf 5460875833932270125068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95667109314694) (lf 878294296514854936) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176731410574) (lf 1117018065000661092) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1513271053890756680) (lf 1112503467102568468) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852433461) (lf 6936642382528994508814) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 1026907585788018718) (lf 12416393365) (lf 12416393365)) (node (lf 2023591) (lf 138550948364346) (lf 2023591) (lf 2023591)) (node (lf 1117010369560772760) (lf 1071960072789655603) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023841401) (lf 8707556838504631844884) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15100797081) (lf 1008901983371526190) (lf 15100797081) (lf 15100797081)) (node (lf 106115557138589) (lf 9150368781461153497132) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 8707502788712033533960) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227941) (lf 8191291202118238208026) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1071960073998024764) (lf 1105927)) (node (lf 6789194545579406164104) (lf 1117002671837872200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 1112473779751305228) (lf 14027399367) (lf 14027399367)) (node (lf 1144046262788374758) (lf 8781316788803793485836) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 29139004497941) (lf 1035911486507892760) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564880044) (lf 1135043458626453624) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5704933445) (lf 936847139119169562) (lf 5704933445) (lf 5704933445)) (node (lf 2040055) (lf 8781343811501069385742) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 864783496760524840) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526441) (lf 139652339056726) (lf 12953526441) (lf 12953526441)) (node (lf 191323345420316) (lf 1112503470458011718) (lf 191323345420316) (lf 191323345420316)) (node (lf 70926621089889) (lf 7231970434992514236436) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 811043) (lf 900827139937992756) (lf 811043) (lf 811043)) (node (lf 4362592303) (lf 9150666019036560490540) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 7305604282303086018568) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 8191201135623248773156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666164743) (lf 11543863340) (lf 936857582734803014) (lf 22541666164743)) (node (lf 59927477723173) (lf 1135023663659057236) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679555) (lf 806225706689396750) (lf 1679555) (lf 1679555)) (node (lf 132507191877809) (lf 738667313292935180) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822122132367603810436) (lf 900805696709787676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 138548935098396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038163) (lf 1112511164757819428) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 1071953477867782158) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361557) (lf 1135014319756378152) (lf 10537361557) (lf 10537361557)) (node (lf 1126003273486450842) (lf 9297870667660967264284) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621479582) (lf 1071971072536854608) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3547567) (lf 8707800032884510294036) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9150593972437638709312) (lf 17114325167) (lf 17114325167)) (node (lf 16175112393) (lf 936845488643768328) (lf 16175112393) (lf 16175112393)) (node (lf 3178821) (lf 8781650068370359042084) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 999902483181191228) (lf 286725)) (node (lf 125906229469349) (lf 963877535123947578) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441222253865304120) (lf 8265096218100487585864) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 16712081577) (lf 7231970428395444469768) (lf 16712081577) (lf 16712081577))) (node (node (lf 9740205152083657170950) (lf 13087703092) (lf 1062958372301406278) (lf 9740205152083657170950)) (node (lf 130304007577765) (lf 1008923977362178134) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 1112479277443743758) (lf 1925315) (lf 1925315)) (node (lf 1085498367919390896) (lf 999895883695505420) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 138549069316126) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430036119) (lf 103366106939452) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 8707709957593427836942) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312397) (lf 878300894926897196) (lf 10537312397) (lf 10537312397)) (node (lf 68723839311931) (lf 9297933718055750565916) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838175) (lf 1062971569863491678) (lf 8657838175) (lf 8657838175)) (node (lf 3326217) (lf 1071938083765469204) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3293533) (lf 1062963873080770640) (lf 1597579)) (node (lf 11745419427) (lf 954870336271843392) (lf 11745419427) (lf 11745419427)) (node (lf 1459221260487139332) (lf 135805658841139) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 62129722662957) (lf 891787501600555016) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 774704907278172292) (lf 15436636262) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468943) (lf 1117015862219309152) (lf 7449468943) (lf 7449468943)) (node (lf 778311) (lf 135799216537614) (lf 778311) (lf 778311)) (node (lf 9224480056518695862450) (lf 8781541968785162420236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1261021641035644936) (lf 878296495940796446) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564857) (lf 105565196386356) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 12013928576) (lf 15101239449) (lf 15101239449)) (node (lf 139104597409980) (lf 936826796409225230) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 14966579343) (lf 1116999921515298860) (lf 14966579343) (lf 14966579343)) (node (lf 95509714816837451367415836) (lf 9298239962830412316700) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 55531981545509) (lf 8781280757807751200776) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473689) (lf 8191201130125690634266) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 8191246184813662093372) (lf 9463472261)) (node (lf 11342766217) (lf 1144021520621748288) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 936847137911209992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298226494919463764140) (lf 8190993956846249820172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1812127763) (lf 864774700667502616) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 1117019164512288870) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430984) (lf 1071955127537877012) (lf 131956429430984) (lf 131956429430984)) (node (lf 16980549861) (lf 8707529813608332689422) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253513) (lf 1116979578335592478) (lf 1253513) (lf 1253513)) (node (lf 8120639541) (lf 138551351017536) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 1112503470323793988) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808609) (lf 7674584206371291693076) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15101075609) (lf 1080971124630487086) (lf 15101075609) (lf 15101075609)) (node (lf 103915996946589) (lf 9150395803058917769260) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443547845) (lf 6936642379230459625480) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 8781713113267584204826) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 891820486949388356) (lf 9597689991)) (node (lf 163831125229612) (lf 963886877818667092) (lf 163831125229612) (lf 163831125229612)) (node (lf 13490512009) (lf 1112496869495832588) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 7305604284502109274124) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 1134990678310223896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483379) (lf 85772107743256) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 1071955127940530202) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515448) (lf 7674584203072756809742) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 963877533915988008) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 139653010145376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338079) (lf 1071965574978715718) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 846758102396534804) (lf 3162371) (lf 3162371))) (node (node (lf 29139809902627) (lf 1008913530995081268) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228243487) (lf 9297996781644673400884) (lf 4228243487) (lf 4228243487)) (node (lf 16175128805) (lf 792723703497785352) (lf 16175128805) (lf 16175128805)) (node (lf 3522871) (lf 8191237164420267802660) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1161947396767268868) (lf 3211601) (lf 891820490170613828) (lf 1161947396767268868)) (node (lf 6641602578041397330052) (lf 1035935129162006586) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 9371954905720602493000) (lf 12953559225) (lf 12953559225)) (node (lf 1117024664420122792) (lf 8781496930589865377800) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 900812293645844612) (lf 13087801408) (lf 999913475076243536) (lf 900812293645844612)) (node (lf 103915460010125) (lf 1080981571400237142) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173263921290) (lf 846775145766289422) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 111830139851395718072385586) (lf 7231970430594467725324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838659603) (lf 1026927927893983260) (lf 5838659603) (lf 5838659603)) (node (lf 134702322458773) (lf 102266124582956) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255893) (lf 108863462883379) (lf 15101255893) (lf 15101255893)) (node (lf 8658067573) (lf 7674728318260832927758) (lf 8658067573) (lf 8658067573))) (node (node (lf 846763051944411276) (lf 900827139401121836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33539064438813) (lf 8855301932278463594524) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321425) (lf 1071986461069115443) (lf 15101321425) (lf 15101321425)) (node (lf 3260685) (lf 8781388854094412939290) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 1071978768916922462) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 1008913531800387648) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 666607515064238088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639378441600868396) (lf 936823497874341896) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7527046286980775231620) (lf 16644595832) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458762415) (lf 1144037459983581280) (lf 131404458762415) (lf 131404458762415)) (node (lf 778255) (lf 96766955773972) (lf 778255) (lf 778255)) (node (lf 8121131093) (lf 8781587004781436207116) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038683667202056) (lf 864777999202385950) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564851) (lf 131953475846196) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 891816085010481203) (lf 16711950537) (lf 16711950537)) (node (lf 140204578824415) (lf 8781713106670514438158) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592731) (lf 1144021519279570988) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187741) (lf 8412490003615593103390) (lf 106115557187741) (lf 106115557187741)) (node (lf 13134604257418382426180) (lf 6051171642093026263048) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244315) (lf 8191237158922709663770) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 8707800054874742849596) (lf 10000375941)) (node (lf 101716168319113) (lf 1008916277022687304) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 1062947927477813256) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 6051198665889813790732) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 954846693215076376) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 1117024658312331376) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 98418103107610) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 792718206342217742) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270031589472165906) (lf 774711504212951080) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3825541145) (lf 136352864600136) (lf 3825541145) (lf 3825541145)) (node (lf 8389402709) (lf 1071964470836232243) (lf 8389402709) (lf 8389402709)) (node (lf 70927023611969) (lf 882802293920530452) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123158188507292) (lf 1135014320159031342) (lf 123158188507292) (lf 123158188507292)) (node (lf 7084401006900703232156) (lf 9297996777246626889772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134705543946405) (lf 8191020976244990836744) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260715) (lf 936845490522816548) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 936856483223175236) (lf 10134610055)) (node (lf 4094009381) (lf 1026937276360065108) (lf 4094009381) (lf 4094009381)) (node (lf 1646789) (lf 1112503466565697548) (lf 1646789) (lf 1646789)) (node (lf 70926084186193) (lf 693631317019148300) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339626131) (lf 711654512359882780) (lf 99516339626131) (lf 99516339626131)) (node (lf 1532083) (lf 98966515908636) (lf 1532083) (lf 1532083)) (node (lf 16443416725) (lf 882803944261713956) (lf 16443416725) (lf 16443416725)) (node (lf 2039993) (lf 738668412804562958) (lf 2039993) (lf 2039993))) (node (node (lf 33537051025421) (lf 1026927928699289640) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 139654083887216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 999913472794427443) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293443) (lf 8707745989688981749780) (lf 3293443) (lf 3293443))) (node (node (lf 55528357437477) (lf 1080962875944468532) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 9298167918430513791028) (lf 12953575599) (lf 12953575599)) (node (lf 16712081639) (lf 7674584199774221926408) (lf 16712081639) (lf 16712081639)) (node (lf 3277117) (lf 8191246171619522560036) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1071964475265761348) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1116999922454822970) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 9372063005305799114848) (lf 1614019) (lf 1614019)) (node (lf 1117024664285675688) (lf 8191237149027105013768) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1155211) (lf 14228676692) (lf 8781713150650979549278) (lf 1155211)) (node (lf 846773498580074636) (lf 1144031962425442390) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480325) (lf 936826793187762190) (lf 15906480325) (lf 15906480325)) (node (lf 2007219) (lf 846753704350023692) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 125355869110316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 135803646115920) (lf 15101255881) (lf 15101255881)) (node (lf 8389500989) (lf 7674737325460087685134) (lf 8389500989) (lf 8389500989))) (node (node (lf 10551960982613777367054) (lf 1008900883859898412) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738221977629) (lf 8855337961075482624028) (lf 35738221977629) (lf 35738221977629)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683)) (node (lf 3178773) (lf 936845489851727898) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 130853695914094) (lf 2483101701)) (node (lf 1333096278779019300) (lf 1035935129564659776) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1630279) (lf 806234502379896840) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 8781713103371979554824) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3154370575) (lf 17047249022) (lf 3154370575) (lf 3154370575)) (node (lf 855780697969049742) (lf 1080989264223535204) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965257) (lf 891811142442729492) (lf 7583965257) (lf 7583965257)) (node (lf 8389566517) (lf 5682263785514463297550) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893321) (lf 954870333990141982) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 116560715481146) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227720) (lf 1112503469786923068) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1148555360443678910) (lf 7231817312605183361044) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12953313437) (lf 878307492130979886) (lf 12953313437) (lf 12953313437)) (node (lf 139100906021037) (lf 8855446054063609479208) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676963) (lf 7305550239107557474312) (lf 15906676963) (lf 15906676963)) (node (lf 3490079) (lf 8707755000186771390490) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 8781650081564498575420) (lf 13221666949)) (node (lf 12416589993) (lf 1080973871060746312) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 806222408020246540) (lf 13490512069) (lf 13490512069)) (node (lf 132507192058031) (lf 7305577262904345001996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 1220629) (lf 1220629)) (node (lf 864788446912544936) (lf 1144046256076603504) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569875) (lf 891797393312735258) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 7674539167076483022862) (lf 1040503) (lf 1040503))) (node (node (lf 87421711769747) (lf 810740301231980584) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 138552693194836) (lf 12416622761) (lf 12416622761)) (node (lf 191323345518676) (lf 936857579513495603) (lf 191323345518676) (lf 191323345518676)) (node (lf 70926889525345) (lf 1062946279015677972) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 2617548835) (lf 878304193998700596) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808193998979228) (lf 9371846803936382615596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400238163494748198) (lf 792718205939564552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473717) (lf 96768030146596) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 8191291226307494019142) (lf 13356032135)) (node (lf 7315365933) (lf 1080980471888609364) (lf 7315365933) (lf 7315365933)) (node (lf 14027399305) (lf 1071955127001006092) (lf 14027399305) (lf 14027399305)) (node (lf 132507192107185) (lf 7305649320498383061004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 783712106397941788) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538930286629) (lf 123155772080156) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672278) (lf 936847139790258212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114833147) (lf 936845489046421518) (lf 17114833147) (lf 17114833147))) (node (node (lf 1946329101) (lf 1080971124227833896) (lf 1946329101) (lf 1946329101)) (node (lf 855787295844221082) (lf 6641602569237720039448) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699579551) (lf 1062963873282097232) (lf 140202699579551) (lf 140202699579551)) (node (lf 3449251) (lf 8707754996888236507156) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044227608610) (lf 1135006071473012788) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 9298167921729048674362) (lf 12819325087) (lf 12819325087)) (node (lf 16711999657) (lf 846773496096194568) (lf 16711999657) (lf 16711999657)) (node (lf 3408193) (lf 8707800041680603316260) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1062958375522631750) (lf 1335431)) (node (lf 6912548903) (lf 1144021520219095098) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 135800692301860) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 7674737322161552801800) (lf 16040943843) (lf 16040943843))) (node (node (lf 147336437276676) (lf 15033983072) (lf 147336437276676) (lf 147336437276676)) (node (lf 1062952877763625100) (lf 1035951068926492768) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 663623) (lf 1062947927880466446) (lf 663623) (lf 663623)) (node (lf 2056371) (lf 8781532961585907662860) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 1144021518205829148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466967) (lf 138550008840236) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 135805525164140) (lf 14430052505) (lf 14430052505)) (node (lf 1139548161054703804) (lf 891790800135438350) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14966579355) (lf 1035935128222482476) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810925) (lf 8855446047466539712540) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772442787) (lf 7231754255613330292744) (lf 15772442787) (lf 15772442787)) (node (lf 3326229) (lf 96767359057946) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 8707746011679214305340) (lf 4630618117)) (node (lf 92919941079177) (lf 1116999922857476160) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 891787497708085256) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007368016167116) (lf 6051171644292049518604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95668115988618) (lf 878296495538143256) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959783715618958) (lf 1135032463510175844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069898653896) (lf 999897533499818004) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16980582645) (lf 7231790287708884205582) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253525) (lf 1026927928028200990) (lf 1253525) (lf 1253525)) (node (lf 9076653869361316282518) (lf 109964048269376) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 1071960077420576828) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70927023841393) (lf 8781343814799604269076) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15101075615) (lf 1008913530592428078) (lf 15101075615) (lf 15101075615)) (node (lf 139101174472885) (lf 9371729710346070769708) (lf 139101174472885) (lf 139101174472885)) (node (lf 125909316706469) (lf 8781289765007005958152) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309861) (lf 8707800036183045177370) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 7674737355146901635140) (lf 1006706695)) (node (lf 3959808045) (lf 1135017066589290568) (lf 3959808045) (lf 3959808045)) (node (lf 14027399367) (lf 806234502648332300) (lf 14027399367) (lf 14027399367)) (node (lf 1080995317913796782) (lf 666609719254876172) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190542357) (lf 1080947482781679640) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080969475564880040) (lf 1144050654123114616) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 7852433477) (lf 1112503467505221658) (lf 7852433477) (lf 7852433477)) (node (lf 2089207) (lf 693632416530776078) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 878307491728326696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 125359358771296) (lf 12953526425) (lf 12953526425)) (node (lf 1567320846488993820) (lf 999907980940656710) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70926621089857) (lf 7305757411287486660628) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11208532131) (lf 954862086377865268) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 9372026947921477763116) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 7674539163777948139528) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 8707709969688055742500) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926082057) (lf 13087637548) (lf 8707863110767084290118) (lf 40134926082057)) (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794253) (lf 693632411363393550) (lf 1794253) (lf 1794253)) (node (lf 16175177937) (lf 846773496364630028) (lf 16175177937) (lf 16175177937))) (node (node (lf 7822230220957885309074) (lf 900827138327379996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568007182266614972436) (lf 139648446742556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134471) (lf 1062947929356861476) (lf 14430134471) (lf 14430134471)) (node (lf 17114816747) (lf 96766553751566) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537361549) (lf 1144006673658003496) (lf 10537361549) (lf 10537361549)) (node (lf 1126004372998078618) (lf 6641602571436743295004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144037465621446814) (lf 1071971068510322768) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3383707) (lf 8781587009179482718228) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044227608580) (lf 864793392365174842) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 9298167925027583557696) (lf 17114325151) (lf 17114325151)) (node (lf 16175112361) (lf 999895883427069960) (lf 16175112361) (lf 16175112361)) (node (lf 3195205) (lf 8781713118765142343716) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 1062952877964492860) (lf 155655)) (node (lf 99517413499013) (lf 1008908580441292858) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575613) (lf 9298113886230101524552) (lf 12953575613) (lf 12953575613)) (node (lf 16174882985) (lf 7305757404690416893960) (lf 16174882985) (lf 16174882985))) (node (node (lf 9740205152083657170948) (lf 12483387450) (lf 1071965571556163654) (lf 9740205152083657170948)) (node (lf 103915728511117) (lf 1026938372113596502) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 96766553120782) (lf 1925339) (lf 1925339)) (node (lf 958547) (lf 1062946278478807052) (lf 958547) (lf 958547))) (node (node (lf 1677910035) (lf 1008892087766876188) (lf 1677910035) (lf 1677910035)) (node (lf 103915996881045) (lf 139648580960286) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 135802303938620) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034554964132026) (lf 8781496933888400261134) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12684861589) (lf 878304193461829676) (lf 12684861589) (lf 12684861589)) (node (lf 33539064504365) (lf 9297996768450533867548) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329681) (lf 1071978764487606323) (lf 70925010329681) (lf 70925010329681)) (node (lf 3178765) (lf 6936714446720102334490) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3342685) (lf 1071971072335528016) (lf 1335443)) (node (lf 15503515811) (lf 963875882702389312) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 806221308240166920) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792429613) (lf 8191291192222633558024) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918820095354028164) (lf 16107266160) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524477583) (lf 1117015865977405536) (lf 97318524477583) (lf 97318524477583)) (node (lf 909383) (lf 806229005626982420) (lf 909383) (lf 909383)) (node (lf 2007157) (lf 891789700623810572) (lf 2007157) (lf 2007157))) (node (node (lf 1261038683667218452) (lf 783713205909569566) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515687) (lf 109963242962996) (lf 1515687) (lf 1515687)) (node (lf 16711852233) (lf 11812208759) (lf 16711852233) (lf 16711852233)) (node (lf 2089087) (lf 8707863079980758712334) (lf 2089087) (lf 2089087))) (node (node (lf 14966841503) (lf 1135001673426501676) (lf 14966841503) (lf 14966841503)) (node (lf 95509714830349899516968988) (lf 6420241643651337650206) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 64328745918533) (lf 630578723212591112) (lf 64328745918533) (lf 64328745918533)) (node (lf 3490073) (lf 8781496940485470027802) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 8781541995173441486908) (lf 10000343173)) (node (lf 101716705222821) (lf 954873081494143048) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575395639430) (lf 1112503466297262088) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007367613317292) (lf 8781289767206029213708) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 1135033563021803622) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728595) (lf 1112519959777230868) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 8781316789903305113614) (lf 16980549845) (lf 16980549845))) (node (node (lf 1515673) (lf 1116999920575774750) (lf 1515673) (lf 1515673)) (node (lf 4362543145) (lf 139650862661696) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 999906881429028932) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808577) (lf 8191093040436098662420) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 105563720745112) (lf 1116988374428614702) (lf 105563720745112) (lf 105563720745112)) (node (lf 139100905971885) (lf 9297969755648862617644) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547813) (lf 7231790284410349322248) (lf 16443547813) (lf 16443547813)) (node (lf 3522857) (lf 846773497975242788) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 8191291225207982391364) (lf 10134560903)) (node (lf 163831125213218) (lf 963886881576763476) (lf 163831125213218) (lf 163831125213218)) (node (lf 14027399365) (lf 891811141905858572) (lf 14027399365) (lf 14027399365)) (node (lf 70926084202605) (lf 7674539165976971395084) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83418980840616371656237074) (lf 1135014318682636312) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 417827) (lf 94568200896536) (lf 417827) (lf 417827)) (node (lf 117112149942421) (lf 98418103189540) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583224) (lf 8191093037137563779086) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15944730714125) (lf 1008898684836642856) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 138553766936676) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 1112519963132674118) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227907) (lf 7305793440084505690132) (lf 3227907) (lf 3227907))) (node (node (lf 55528088969251) (lf 1026919680415924276) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341871) (lf 8265006135112823734324) (lf 8523341871) (lf 8523341871)) (node (lf 16711999717) (lf 6936714436824497684488) (lf 16711999717) (lf 16711999717)) (node (lf 3440955) (lf 8707745998485074772004) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 936856486444400708) (lf 1106053)) (node (lf 8412526040113757855906) (lf 1080966174479351866) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559217) (lf 9150621006130030886998) (lf 12953559217) (lf 12953559217)) (node (lf 1080990369708572840) (lf 846751505326768136) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 7379454317793297612932) (lf 13422911560) (lf 8781713142954398154832) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 1117010364661170262) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432133) (lf 882803942785318926) (lf 14027432133) (lf 14027432133)) (node (lf 2023669) (lf 7305757406889440149516) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 1080949681804935196) (lf 5838725143) (lf 5838725143)) (node (lf 6936804533563976614036) (lf 105564659515436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150857) (lf 108863665078342) (lf 14430150857) (lf 14430150857)) (node (lf 8658067565) (lf 8191237152325639897102) (lf 8658067565) (lf 8658067565))) (node (node (lf 1302559) (lf 954857688331354156) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 9150449837458353291292) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 1071986465699643500) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 846773497304154138) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3375461) (lf 122057602891870) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1026926277485690944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 806225706286743560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399468076) (lf 8707863076682223829000) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1171471) (lf 16912572540) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 1144037463741677664) (lf 131403519221903) (lf 131403519221903)) (node (lf 909327) (lf 98418103058452) (lf 909327) (lf 909327)) (node (lf 8121131061) (lf 936825696897597452) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 878307491057238046) (lf 10268893333) (lf 10268893333)) (node (lf 1466535) (lf 138550545711156) (lf 1466535) (lf 1466535)) (node (lf 15101141145) (lf 891816092325429308) (lf 15101141145) (lf 15101141145)) (node (lf 140204578824383) (lf 1071934785230585870) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122606218043535) (lf 810743599766863918) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472891) (lf 8486276979910565527582) (lf 139101174472891) (lf 139101174472891)) (node (lf 13134604257418382426148) (lf 792711608869699592) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277083) (lf 8781532969282489057306) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3539315) (lf 8781587031169715273788) (lf 11074117765)) (node (lf 12416524453) (lf 1008916280780783688) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453641) (lf 1071931485487259656) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574767) (lf 792714907673067532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 954870333587488792) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 1117024662070427760) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916691) (lf 135801498451994) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 6936669404126758780942) (lf 16443416757) (lf 16443416757))) (node (node (lf 1270046982769180699) (lf 878296496611885096) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8120639529) (lf 138551887888456) (lf 8120639529) (lf 8120639529)) (node (lf 6510256157) (lf 1071964475467087940) (lf 6510256157) (lf 6510256157)) (node (lf 70926889590897) (lf 891809493175287828) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 123158188507288) (lf 1144009972192886830) (lf 123158188507288) (lf 123158188507288)) (node (lf 9298023808194401697964) (lf 7379562415175108132908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9003074083391570215076) (lf 8707529810309797806088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309867) (lf 999895885306118180) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 10470121500) (lf 8781650085962545086532) (lf 11208351879)) (node (lf 3020201997) (lf 1035944471856726100) (lf 3020201997) (lf 3020201997)) (node (lf 13490495625) (lf 999897532962947084) (lf 13490495625) (lf 13490495625)) (node (lf 1657386792662171728) (lf 792723703766220812) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117108525670547) (lf 756690508633669660) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 102265050841116) (lf 1466531) (lf 1466531)) (node (lf 134704470204565) (lf 1112496871106445348) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 846773496498847758) (lf 2056315) (lf 2056315))) (node (node (lf 1946378253) (lf 1035920282600914984) (lf 1946378253) (lf 1946378253)) (node (lf 105016045559963) (lf 138555109113976) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 999913478498795600) (lf 140202833862815) (lf 140202833862815)) (node (lf 3318163) (lf 8781532965983954173972) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 1080971125033140276) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 9298185932829023305780) (lf 12953575583) (lf 12953575583)) (node (lf 16175128777) (lf 8191093033839028895752) (lf 16175128777) (lf 16175128777)) (node (lf 3309885) (lf 8707755005684329529380) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 107763951730756) (lf 1597573)) (node (lf 8412526040113757855876) (lf 1135009370007896122) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630403) (lf 9372081028500401651824) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 14362435670) (lf 1071978765695696990) (lf 1171595)) (node (lf 1062952877965025444) (lf 1144031966183538774) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758931085) (lf 936847138313863182) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 1134992877333479452) (lf 10671546503) (lf 10671546503)) (node (lf 9002857884217955877012) (lf 126455380754476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950551) (lf 122057804611678) (lf 16711950551) (lf 16711950551)) (node (lf 139105067180221) (lf 8191246159524894654478) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671579287) (lf 1008913530458210348) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311925) (lf 9298059818845317169180) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 6051162634893771505672) (lf 6913040483) (lf 6913040483)) (node (lf 3227925) (lf 999895884635029530) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 7305793462074738245692) (lf 4630585349)) (node (lf 10920724715757726105608) (lf 1080969473014235200) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5839069255) (lf 98418102960136) (lf 5839069255) (lf 5839069255)) (node (lf 139104396091565) (lf 1062924287440945160) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1215997190170861574) (lf 878287699444989976) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071961176731410598) (lf 1080989267981631588) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7584096337) (lf 936830091722645524) (lf 7584096337) (lf 7584096337)) (node (lf 7852564565) (lf 6051198666989325418510) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253527) (lf 963857191004717086) (lf 1253527) (lf 1253527)) (node (lf 2023615) (lf 125356808634426) (lf 2023615) (lf 2023615)) (node (lf 1008923978503880856) (lf 999902483382517820) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1148555360443547838) (lf 7305604288900155785236) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15100797085) (lf 900827139535339566) (lf 15100797085) (lf 15100797085)) (node (lf 139100906021021) (lf 9371954888128416448552) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789637) (lf 7674485120582419595272) (lf 15369789637) (lf 15369789637)) (node (lf 3522847) (lf 8781541976481743814682) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 999902479959965756) (lf 13221798021)) (node (lf 11879653513) (lf 1080973874818842696) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 806225706555179020) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735727) (lf 7674512144379207122956) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29138736029715) (lf 1026904287253135384) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320616) (lf 1144046259834699888) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8043744303020015894674) (lf 891811142845382682) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974951) (lf 8191048001141289992206) (lf 974951) (lf 974951))) (node (node (lf 120407194837147) (lf 878300894658461736) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 123159664394326) (lf 12416622745) (lf 12416622745)) (node (lf 191321466372124) (lf 936857586157355078) (lf 191321466372124) (lf 191321466372124)) (node (lf 70926889525313) (lf 1071953478270435348) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 303139) (lf 864790093830291508) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 16040911075) (lf 6936669400828223897608) (lf 16040911075) (lf 16040911075)) (node (lf 3506485) (lf 7231970443788607258660) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 11275427880) (lf 8707800060372300988486) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 1117009265149542484) (lf 7315234829) (lf 7315234829)) (node (lf 14027399305) (lf 98415686975500) (lf 14027399305) (lf 14027399305)) (node (lf 16175194321) (lf 7674584201973245181964) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136348821) (lf 878304192388087836) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661720085) (lf 131951865233436) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 1112503468176310308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599019) (lf 999895883829723150) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878293) (lf 1116999921246863400) (lf 4093878293) (lf 4093878293)) (node (lf 1126004373065261234) (lf 7379472332187444281368) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144037465621479638) (lf 1112518864292118608) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3482023) (lf 8781541973183208931348) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 1135014320561684532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 8265042170506912530496) (lf 17114325179) (lf 17114325179)) (node (lf 15503794345) (lf 882802293115224072) (lf 15503794345) (lf 15503794345)) (node (lf 3440961) (lf 8781587017975575740452) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1071965574777389126) (lf 1597575)) (node (lf 6912598055) (lf 900825487919087680) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 16577331251) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846282987) (lf 8191246156226359771144) (lf 16846282987) (lf 16846282987))) (node (node (lf 147337511018500) (lf 15301959780) (lf 147337511018500) (lf 147337511018500)) (node (lf 1433647) (lf 1035951072684589152) (lf 1433647) (lf 1433647)) (node (lf 778321) (lf 1071934784022142990) (lf 778321) (lf 778321)) (node (lf 1859795) (lf 7674737324360576057356) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 756691608145297438) (lf 1253401) (lf 1253401)) (node (lf 417831) (lf 123156980039726) (lf 417831) (lf 417831)) (node (lf 16711868569) (lf 130853695766579) (lf 16711868569) (lf 16711868569)) (node (lf 139105000128700) (lf 8191291195521168441358) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10671546511) (lf 1080958477897957420) (lf 10671546511) (lf 10671546511)) (node (lf 68723570810909) (lf 9150593952646429409308) (lf 68723570810909) (lf 68723570810909)) (node (lf 8634112179769926238370) (lf 7305541231908302716936) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375385) (lf 7231970438291049119770) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 8781532987974186729532) (lf 2483200005)) (node (lf 11342766245) (lf 1135012668542779456) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575462789314) (lf 891811141637423112) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9298240007368016167084) (lf 792711609138135052) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783713206178758790) (lf 783709907374686232) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 1144039659006836836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159329734856) (lf 1062947928283119636) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712114405) (lf 7305577264003856629774) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094446217) (lf 1035914785042776094) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 123158187999296) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 891820490371940420) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023841377) (lf 693635715065659412) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12953297049) (lf 1026927929101942830) (lf 12953297049) (lf 12953297049)) (node (lf 106115557073053) (lf 6862999537914772619308) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 639585922467348488) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8781587012478017601562) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 8191246189211708604484) (lf 1543577607)) (node (lf 3959791651) (lf 1135017070347386952) (lf 3959791651) (lf 3959791651)) (node (lf 114912455614601) (lf 98418102992908) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144046262788374702) (lf 792718206208000012) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46732801155093) (lf 1080971123154092056) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564863656) (lf 1144050657881211000) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5704818709) (lf 999897533902471194) (lf 5704818709) (lf 5704818709)) (node (lf 2023655) (lf 792723703900438542) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 900827139132686376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 131956428636256) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1062958370958917683) (lf 1826911) (lf 1826911)) (node (lf 70926620958785) (lf 7674692292762348781588) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15235063971) (lf 954870335466537012) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 9298059828740921819182) (lf 8523358271) (lf 8523358271)) (node (lf 15503777959) (lf 8707556831907562078216) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 846766898489557028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098481635332) (lf 11678081070) (lf 8781650087062056714310) (lf 9740061028098481635332)) (node (lf 59927477723149) (lf 1144030862913814612) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925325) (lf 806229005224329230) (lf 1925325) (lf 1925325)) (node (lf 16175177905) (lf 882802293383659532) (lf 16175177905) (lf 16175177905))) (node (node (lf 7822230218758660702340) (lf 954848892238331932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 95668115193886) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134423) (lf 1071946878650048548) (lf 14430134423) (lf 14430134423)) (node (lf 17114816731) (lf 7305757407988951777294) (lf 17114816731) (lf 17114816731))) (node (node (lf 12684861595) (lf 1144021519011135528) (lf 12684861595) (lf 12684861595)) (node (lf 1548349) (lf 6862963500321660567580) (lf 1548349) (lf 1548349)) (node (lf 1144036915530088606) (lf 1112519963803762768) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178761) (lf 936830094944108564) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499043) (lf 878307492936286266) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 16711983305) (lf 1062946278210371592) (lf 16711983305) (lf 16711983305)) (node (lf 3227973) (lf 882808892869345340) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p34170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450e2ee833ca26b00640089125138e163c0de81c31156008400885230a5a03ec435888f112621cc437807d225b03746e649c78dba0aec332848b09120094010914f0b1e4554896852d0a2a148451d88e1151e135c3ab83470db2042c56c86f50e6e1ccc19683d707f60fdc32e85d7138e284c352821b05ca1b2419089f10fb60e043be87f38fe61002896c2bb2292453c8aa858f0cca451437485230a2e44b48a19151143e1d5c89a8a5ca28744a436e8665118a450c3ab82d7229a23928a8c6dd0cca45443ab88c51446289c1a686d902161324095879f0f4a1df43bb88170f8a13dc11c8439043628cc4d9865907f61ce28a8d15105bd373604c80971b5237340c88dc0a28b1b743328a3b0c2a1d5c56c86f50d8a1cdc38d83fb2289455629888aaa29f453c15d5153889630fa8a8d14d115d44d68a682dea25b12040128019002214c42918517226a14b42168441111e44b46fd8df9089637da8a7c88b0ec2226a8a6c6f50e360a2438f514b94761d84552514985761994240914788e6446a8a2c63907ee448e4e391231345450e46287570e96239447486f507f61cda889c22f0679444621c8f768577120488882bb119311cc34184c08577444415d887f222623228a0c7790f4d232646488aaa27315d40d8511f85da1b7438086a49193232443b4df1812a3a6413b906893330254228844f1d2e09dc83048c9914e232400880190c0626640479139090200942fc842f223e17b42219141089637c28a0c0971b6a0a94711511f812e36cc1528e189333232430185ed0bf2147c2958df10032110c2408011004a10bc046911e9193006430185ed088600942fc8481002210bc89488c90a3e14ac4cc8df0a27f0cb43524999812e225c44988a3113e10e420f9063054a3c2a4c1c98303da07ac4f34983933207bc4c1513d945e07b44c448c9a25a232289dc2eb06210c561758314a273025c71582a51b6d44de11c87c50eee1e940955111a222229a89ac01900224482899c6f50e3544c62c984bea25f223c896c07d10d544ae3879012950f2a1c20f8a64a24f05040474e8784de09c4743512384ba284a737cfd104ee39ba88bc2990772084a888d111222d448623c808ca22f445c8908481004a006400880891156228c2fc8603085e227c221888f1bf210e444b85111126107c6fb51218902009400c8011115617e4301851f0a5610bc2219120a22f12040128019002222ac43b85f90bda180c217889f1146110c447807d10d6147c2958897112610e420f900c85770aec3249117114e19c432a8657224621dc89388ab10d6180c894c07d111d449e45188b30912120401280190022449c22188ab0bf2147c2958531085e15dc447889f112e224c44d85610872107c82f51278c0622aa891d1231155449623c808ea24717e4301912310ee227c45186d7043a426441a877d0f8244941a6886aa24b025411b81e303da0a6443d51238032110c2408011004a10bc28f852b22430234447911f913e228c44b8893083e384621c8e10a23b0514047511b8b2612f288cc83510ce1e7a88bd113057544560f68234a22719e4453510f8e9a28da885c2770c590aee2448481012e009400c8011221e112415d86df04560afc1f683fb07f244444b98acd146e2b544a085e7221610bc55a8aa10a62148c28b808f11ba29cc545857f00fa107c2b48e14a22317b4455510f914e22ac6f8c603111d0aee04b82b9057637c4453510d90ce205a885c7590e9a2b4456a83fb22131bd439a4df18bf222aa15dc4490c1e184416282cb1146004401182110892006404682bb10ed365e04a8d9d04de365a6cecda11b3a112c6cf4d97812a365c13b8df08577087436b848108920044012842f113e222c43d834703da08d43e082bb0b2e1df444b88350872175215dc5110a3e224c435841f00fa37a215cc2b906660aea883c1dd045d1e664238798861f0bac18747258e4a1a44390510585da1bec1bd510385da0dd2880c6c70e45100e1ed84030642430c3f950ff97fe304c3ae8c14a1fb0fc439b50fb830a025402680a6a1f312ac2508f151e3e43de20b90f58a021102879c0950522126402780a8a1e320fc3ffc8510ffd43be199841289f31b6427c50a380a2428a221c417088543b604a8051092e02a2875cadd154a1d3451d50e986b60d840e750e7850602a2872c0970175088e04b80b901760234045811907f20d8411150b1812a42c2871c8610f91438604f87698f161da43ff8422a1bf156486ec78d21b7211c41150d98b52108a3e7c5a90086108a3b7c76f0f9d435e30b848ca1ab1a0426150d38086108c0fd90d190061ef641487bca19f150435250cd87f20cf2865c545091942be01d90af013d432633b84c0a18f095c046436386c6096a40cc4f50d1a2064862c8651099201e4308806a187219c3ed50c18f9221843c350bf84a2023285ec4910ce6130285dc3fd0dea429a85cc7870f2721843c950b7826a0cf285ac8610f5542ce42188290f1d42c624980a8a15f07dc856c78b0f7721443dd50ab88fe12fa854c4c909e9429e36e856f0e6d088e36f822306790de61fb870106f1429636c84c90d6e107c27b85b3102e219c41750a3892e10ba850c6dd0cb2427e11585e2a13b0cfc17181f107260be284dc25504860cf2607c6d70db2303a84cc5970ba52f6636986d717b1) (ReplayFast.packedGroup 6 0x44a406d82fb0fa61dcc42a88a7129a21da894c9170e9e243a4fac9f50e9e27b26e6c3b9077e373443b47db86421f6c3be88530dcd3736008802101f20fc436e8019081a163c0de87370e72022434e9187067a21bc4418873023a036c6e68515225125e615d83f112f20d4c20982d111e1272e0858109126d25e647888ef812a0b44477829a929b0d3c369874f13ea1abc37348f1915e1d3c45348ef812a008c00882d10c6a084c14a45959136165415d875b0ea21d14477894d11e2464c4e589ab078245fa4a6c979129a25cc1e08f878c6e1c92478c2bb0ea222bc47782bb0eb6165404c80950046004437a88f1133e0f048b08725233a1c7c0c68a0f0c721b244878213156a27b41c481ef1f0d45ce363898f8ce21c6a478c8ef07e21b7437a87350b2a0aec47886c70e3e0f0443d48f191e219c439248f1a2f20f044c7854f11e123be15d875f0e8a1d6c2ca86e3147e262451b8a430c6e1bd4390871b07961b1c29c91390395165615d88ef2316165489eca430ebe2ab22cac2bb11de28fc37a859512ce28ac3ae8aa1069e1b4c4dd89e30d921c7c38d837f076618cc5038a9907b21aac8c84aa98fee216442b49bb872645ba2cac2bb147e09ac04c875b0ebe28dc4ad859513ae45bc1bf8387220a27f22cac34f0dea1b74369848905d61b2438d86210c6644f451786ab0dce21543b988310b5e16542cb86a51466194c39a873312b30ff427d857891df0aec4ac917511de0dfc8b98a17075226ea50bc9cb155a1cec55449cb8ea21d1457049bb95a226ec3a88a17231209744e55189812e0b2c8c449bb812e281c207825d231226ea8c3c0230032194c32b822e95a3461c550875115a1461e3a7875b15513cc650b874f141d256615d88ef06fe09ac011801107860ef41d7820d12b2461c798916f13a5461e008802101f245dc8cd874511a6461c4f1519b91d227e48c3c0db03d639328bbc9070e8a246a798c6dd07e21bd439a916f13c61d6c8bb89ec9c9b026404a8f3102de39324acc2bb11de0ebc4b3875b0e8a25f41f886f5230d23be1358099012a008c008916111361d6c3a887452336467c4bc895912fa1c9437a919d0c661c7c0c6821112d61b244778955071a07c47c3519f84d6226c3ad87510e8a466c8b0919f142e286c1f89180a33f09ac44d875b0ea21d148cd919f23420fc48c088ae9f0f026404a8f86a3031b7439286f5230146861358099012a008c008891b15c20e34392863304222afc0f68f879f0e05bc738519f9166025404c818d115e467601080110dea1c7c36386c901fd466e245848115aa2b4439286f5233319048cbc6c50e3d465655087431559464e3ad874515aa0b444d5517987860f2c8bc519188021fdc3ba88570dcd463e095914110b90c5e1758316a31b220c443838722dd462e3a287471455462632b82b8a30f25644b9897d0dba1cd432b825d12a1458604c82ed22c1461604c89f515c20e1c1f89103142d460e04c80951e823e1c0b38e70a30319c439a517f812a2b548bd89aaa2fb0bac1a98312a2f718dc14d517993121d7c4ca51778cae09744d7517592ce1d444bc5173a2de45c64f1875113e945be1a786d305c61abc0f5916d8dce0be48b5d15510a928fe51f8aa90ea628aa51fc7510ebe28fa4d3c9950ea2269a365c6dd0d9545a634c871aa2730ff489c4f3382de3cca8b3c6c90e3d459636491638dea1c7a3d1c8590f4545861f58374a2bf03540f18314a273026404b8119227145761a986cf05d6008c00883bd06221c943198637042120e64258838a2b7455c09347a190ca1e828acd10d0f3d455e3d0915590ca1f4a8a8c7010e6d453e3be87db064144964338834a227008c00c87350e6e195c32985032225430e09389c78642430c3cf42bb857621da424c84b10911b2e1f886f5228a1cda15dc2bb0d9622ac4e39124a2931d843a48a42a24b222c3a588b2938f271c29888b30e92226a4e3d125138d44d64dd899504ba281a896c9cf1356097450d49c780420044459886b0e92226c291852d1126223c03e858f037a070c439886f01f644b2365c2bb0cca122c24089c707e244d436591491156226c37686e90bfe1d5420988af07821bd4320871aa2931b2c8a79135138e0aec45586650dda17cc2ff889b0eaa0fc42458481081e452416186410e4a22ba8a4c6dd0916008c00c865d045e1ce439a9155226f1a7419e512f869a44da52ec7c510961e92365d14f226a271c8a482bb0d96297444d4a9d937609744ca4a5d8dda44941f880990eaa44bc38086f511ca297454e8a1700fa45646ee8369081e3822897c7550dda44941f886dd0e6e1cd48a891570916199432e912f22b20aa48aa833ca2b3008c008841310d622bc44783bd078201f4441820d10f607ac6f65155804200642818ad8a25f44bc62251518032009436e83f10e6e43d439a86e90dda449424080110bce175c2ee842f22a245548ab8d571a86113444751578972223a8aac481002200942178c3b187e3114225888ea2a3008400c86a5067a13ec56cc1a102391b2e89286dd0cca2a9429e88e10a7e184c30a8a590eaa1b2c2668599097201f456c8c450dea1a92892c019002244928a7c9c7226a0fc436e82bb1156147c8a287370dea226c3aa88ae953b1d5425c8a5c95072a0c54e84391499451624481b90af144d64e381c52269)) (q (ReplayFast.packedGroup 6 0x1ddc0df88678c0e14fa3bbc3d7013244140108011020223b43bb872487af0f5c87540f38432026404a80230032004436388670e3e1c940c686f501e623d446983d706b6241c319863705a60854209833304b6181c0454907a32a1d6c3a28ad491eb086430288b291df23bc51588f5155923be8a4910f15a922ce44d88b30e92229a469c099220a12240118011154a284c4f88add21d61d240da8acd128a15ec31986370ace2ae44d1821503e20e1c7ed48678d8e0264882886722c6234a46ec6dd0c0a17d4300859f0c821a94196832f0e6a197416082b491a7086424480210022234c87585270a56144407c85770c0a17d447788dd145623d63a58aa091a7086424480250032233447685270a56144422085770c0a17d447788dd140e278c48388d315060e2406d8f5c91df00640128441143627e448d8a9514c223a4564838901b610e47ae48dd8e92237454589ed121e283c06d856107123d82476c35b091202645528a1313e2244c56e83890e922b34169841307de25142bd88e58ace052c7d248cd8042004445748678042004443388af827a03e2433c6c7115e086438f87250dea1dde8bb877713c61d144fc477781324414011801110ce1d6c3a28ad514360b4c3198637071245fc10a8777157d219e04c9105004600445038aad07121d0c43348b98cba17ac32048afa2c60f5a433caa10c6618dc10a8a99132a1dde0f891828d971b4c35690a90dce219c40b46878c661c6a15dc6c90629086610c86871135086615d82190d531d7c44543d7a31644f210cc3d7027a086434382bb10ae06fc354837f078221bc36585130eee22bc44146a987ae06e40df814704321a1c15d86a9120e45dc3ad83f10dea243c45c871e8d530f5c10c868705761aa4365c6cb0f8b226c3a288b28d530f5c10c813d10ae1a1c15d85130e4a1ddc354889b0eb6229a3bbc9670a9e2582354c023002218cc31b82131306460c0bb8e4c84331a1c1eb82bb0da628fc8ba8ad1142e0d741a786dd0e4e0fc446688e511da04dc09e81b91172086419e82eb0d4645c427886af0dce21543b987d3122e23bc4d388af0742461210cc68705762b4450b83d7147e0d741f881b9117204f446688e523121b748ba834f0da612240118019043208bc8c387390af2144c35485e50dce215442d87730eee1f4c3e288f522e2245c47789830469245e171837f05f6038444948f5804600448be831507720842476c3f10dba0d7409b88ed228a1cdc39c869d230e0cf2476c481004a0044289851d085923964838751122d233615d8687147e06fc1eb48b98dba122434886950e6e444c2bc46a98d521ab453d48afa2de21ea3ecc3f713e91dee3bd87d890ef0b8c17d468787ae146429785250576163c0dd81c5129a1a1c369887710e6225c4458893111e0d3c08784c90e8e1ab445986e70b2a214c329877d1146205c21c84f68d0f222c3ae88a68b2b1b7437a873287c329fc3a38a2287af0aec2ca83d707c21a1c39d88ae8d0f1a1c1a886d312fa2b843a986a9148622e4290850d14c22a5403e810b231e1b9a45cc1c314fe2b842a9891a8d0f239439d88e887c321ac2ca83e103860aec36983510d0e215c0de88830d5e21bc439872181b6042439081268d0f16541f081c30042004407c868707c20f5c2ca82bb004200440e180fb0a42457445c807d10ed1a1e15d835107c2165434381c3037a04b409580d50212215c47680db12511a1e15d83510da61e9c3bc885d0d0e21fe35686e690af0bac1de83530d920c4a343c59507c206f41eb82bb10ae1a1c53f874314e51a1e3d3877910ba1e7c3be881706a21b4c28689cb0dce1a1c45f8ad5151621fc4a048bf8e8622ca45cca610e86295242bc7a70ef221743cf877d102e0d4436988570dce06f40e186d30042004434386a70d5e22e407d89dd077a45f245cc50d22ba272c49489e110ff15a427a485794fe215c8ae86af13f1215e36987208eeb026404a80dd0ba6063447c47218f4e1de442e86e68ba7037406f877487c3222c1eb82bb0e8e22ca1ebc2bb0b2a21fc1f0858f0dea1b7487e873707ae0fdc1fe83fb0ba6215c39088c50eba237242bc95b0eba25ca390c10906a21c84362871b0c721f6c3ae8a0f1e62270a3edc9fd136609744c4477591f20f244eb47218da61dd43ae89fd13661c8451747758da6283c4e18ab50e430b9410d86ab0fb5174e496875d12810f8637a86dd00460084008858f21fa1cdc39983d707ee0ff41fd86490ca645cc2e9898f07c21b24362891f125a24ac499892901fe24ec109838101be26ec0f789231e820f2c0e345d38da622e446288bf119a236c1a7821b0d5a1b9c42988570efa1dd441a87f72132100446b837f0c661c921f0d1730c921b4c010801106a204244c786c90d8a03fc1f0895112c225bc4b5895501be087c2cb81272232174a1f0c0230d92004436282130d4e0d441f088f50e42071c1e5918d10f523d617186c50d921a9c04c80950c6e1c644c1818d11ea036c72648f5869e1b4c47a821b0fb50f8636989af13a6086c1f082e50fb5219e433885290ff21fc6e64f3184ba267a6e6c2bb129b22bc3a9888a91e3212c3e2487f929a21ec15d88f11b9a462443f4dcd87e227d412e888693eb02644bcc2ed0e020df24a6c86b12f20ee41df83ab06fe165415d83511b9a3cc417289f50d5e) (ReplayFast.packedGroup 6 0x10cc0e18099012e00842fa85f714ee2ae44898a59083e071407d88e10b1e03747b58f3503223af2462c8c50bea2372462c0250902004421981c30916025c010865b0eea23e407d885711a2273c47489f914fe2afc564864d01be231446d48d18386008400888f901f6215c00c864f11b61124221860b0a2e23441eb89e7156229ac46b80df22212346010801101f60094240843311a2240c5328a8701ba3dba327c64f0c96270247cc5310a5e182a46dc8db0a5a23760de894491b706f449843d7804a006427984470902004421981c300421124305853101f6215c46d84390c960f5a46dc9c113d629bc46d864f01be231620f8f6e8eeb0b1c15c43d78132025475290631f6e3ddc20f816711fd0e361c680f30432122c2408025003200441eb892d2176290c3a18a3b0c1217d429185170c02287c220842d1466196c5118a27145e10e4325841f20c50f5e1c680f30432122c2448481012e00940118021003200440c78775147618242fa85230a2e180450f8441085a28cc5118a2707ae28bc21c8a430afe107c2b4905e8eeb0e34079821909161204369874314861bd43ba86c70a4a1c7c38d88c506fe0d442c788dd0bd628bc32086ab078e0f2c37389d711f2215406d87db8ee61f4c43b47758dea1b742458489090200940108a230eea289c26b810f0fb6157c365834513ae1b2438f871b078e190417589078b6a1a923edca230eea289c26480250042122426b86ad0dc61b4c46e87db0bd617dc3648a2f143e14ec4eb841f068a1b9c42a87731026138407081c111f11dd635686f50dba1b4c28a85190ada287c46287370b2a23741a883350bb617ac373850b145e2154263841f0ee6204c27080d50ee91f6608784c909ed0e3607982190eba0e343ec85eb120d1f663ec85f7120f163c46ec6f50dba122c48b47d9891612242408097004a008c010801907ae17d452c87d921ea176c2ca47d98fb2284c1ec82e509020044012842f0dea237434986a70d8e1b244f88381120e243e36e856d0e6e0cd42854907867e29dc29d89070feb1f4c3b987f50801241e19f82fb01c2070448948dd95721bd4245848111ba149428688e10e3e1c6c547834902160dfc32083c7079627c448986b901b623be8ad887691bb2ae437a8489004a008453b841f0b1e1f6c26b851914ee122c240802100221c7c38d8641078e0a241e580ff13e23d3407089128fb71bd436e87370b2a0cb42eb86a487af1bd430586bd0a46145c26b88dd0e350e363a5875d01e608642458481004a00640088add0c1217d429885230a2e18042178a610886196c56488e914fe2a5455f86d70b2e1adc26484390216107c27b9063102e199c3be882f0b5903ce1eb80f311de006410c83d701e61f6c36d86bd0c1217d422180250916008c300859f090200442178941012e0e3432e83fb04420ad4125825705821904453890710f626543b08988920f287c3b08a4c90f7365c4cc8df1125611341388fea81e70f5c10c80f30c02243c566887b120d243e10c80f30c020f5c43d8907123d21ee24580970dba0fc4884890f10cf088416382b481e70f5c45380f307820ef41d7837f10f624a4455875b140e278c54c82e50d5e219a4a0c481126711cc25e492b812a3aac1378ff49253268c3ad899490f7086407983d70902122c1e08641077a182425e801100460854441889f10f6223c0f88625113612e47fa4923828a022a48fcadd0e922a923bbc2e30d5e1dda472c5010af11f160a281ca8d0f1b1434346a984420ad21ebc2190c0a03cc1bf83d70d4e1b1c36486a907820f0c3e285fd1106227c43d82e310cf07c43bb46a98432181435447c5954a29dc2a789128eef1b4c1a2916c87af086430283d70dba1dda1ebc2190c0a0f5c3bbc7c511550f5e012848b004608642fe85f10b3e0f5c1c6c6f50e6a0e3489f43d78dea263a1c6c6f5091216544ac873486230fec32b8221057d03ce10c87770c0a03cc36491630eee03cc10c82eb06aa1b2418882030626026488283d705a6104c09e83ef07da0e3407b886691671a6c38f438d891215ec89688b3071a1d1454e48b394261d14503438d8132268c552894512260e344724777843203cc17583550d920c44102820309161204320872481e7086424584890902025c0128023004203cc3bb860511661af436d85f50c0a1bd438e88dd09ae13ec48bc7370b2a23d61fd865c8eef22ac48f82190eee1f6c1ad80230022241c48b83f108260b3410a88f4923f08643bb87db06b6008c0088acd120e0fc420982cd11ea247c10a47db8fb62a84566875f146d1f6e8a587db0eb628aa47ac7770132441410c88f5123e22ac48bc2190916241c3ed875b0dba1bd448b8a2a923f08642458aa1159a1d7c4838a370dba1bd448bc35b07e21cd420982c7121f17ac32e48f5921e23d43ad875f122e28dc1ad841307e2241a47ac4810916190450989f11572268c47a8acc922f243c3ed875b141e28dc4cf82c704ba270a487c4810916190450389e315422a644ca88f583e20e1c3128fdc8fb71d743af8aa08eef026488282190eee23b447a82c9059e448c3ed875f226923d610c80f30eee23b447a80230022243c1998917064a096c2fe8214922f02548bd490fa3021dda354c8ab0d52226a47ac1450a7244e40e748ed86b60fc4469c2d308251dde079821907ae))) (q (q (ReplayFast.packedGroup 6 0x94410b49e7882a123c21649d7812e15140d589d690c71e043c4c8630f11278e2c684bc93c3105402b842e93bb1c3c82049138132244a1bcc2ed06f1211e02084df0ab61084411c823108e20024ebc15d003602e24e9c17902e239a24b9c6ff0e6d1f264b987c8939f124c3d349cb87f60ada4e1c0ff03192706032804701111eae05e86570af51e563d580e510c21e524ddc715108126ce2e48212935f05140e749ab830a04f40e449a78e2a18b2420c8410c59210e3c78829108618b44d1c70f20a12136426868c933f05444ccc00b04cd26560268181019204024c7c3691f811ed600e8210810f20ac3da4085810e0004042498981d21e5e42887969307030c0a8497d8f5625ce43087fa92df088415b437785da0dda4b5c06521c9259e24689618c3e1874352495b882a012c237842e92b3204c83c84ab20e9204e250849f20fd1e863d0881292ab00a42464951823e03ea4a6c0b516092526398857a928b01240a1824d0125250637d8376927f106c352493b8f9221843f549378b0a1562498c2f303f924b6871883c92571c9458e492989b2156a3f6c8470fd91e463f88790903f218c40f48419082436c2ac491b812a246a493c415092e01442e4842e923f025c48dc0650171245e01888e0922703242a2815c91ff00c404f48d78dc21b742bf48a788fa228e37086dd0aed225e0b387208dd71bac3524427884e127c25b84b30942128c2c488a30b02229c0388581112e22e484b489788fa225a453c47d08f63cbc795850108aa15dc21f86531695109e453849d093e12dc250858108fa23fc2c49065210a421c6b590811ad2125c0d28ea70af615e446b87310a064124213806f067a051c20681ce92170bcc10944279ad235ac24080bf0562196432b833d028e11b4376853f084e182a481c031010523fe24e84a30b123c723d7c8470f5d23e60358459088523a615a866291c322fc04f48dd827a13ac07d48d78e2a235a46dc13d09d6032402a80fa91af09fc0bc862d21660282468c87b1049231623d848111830bc4177802c917f42cc31648b98bb6115c22148ab86d22c32453c495093e228e451849d0946160423e85891e26225c83248a38b1241c244bc501034a15e2245c03d0915224e0cf81a30679223e10e909890ff42cc315487b9052210a439c057086121ae2438578906b1b741fb91508e6f1b7439b4817809611bc21840f185d603c41ab831286eb0bb41ba47fd83ae42ba3ecc13d03a10dd61fa83748fa70d7c1f884128f4f11cc25f478380ba1df604f878b01061de642887828eeb181429e436d85ca052c1b6477385ca0db2390c0c302991aa61f0809e8c9f218c3fe45d38cee12f22d9c14d098f42d43c3448b813a10841f0c7910fe220121c6c16f01390c460a0808a85f7037c43b4025804a223c10c860705f50b3e1fc82b4804b086417d8605004a22aa079c16f1e690096079802506a20d2c44581c510d50096369838d01e6008400883110a32193c01281c301f6215c0de8893110621cc43786ad0e4100963278311071a112417d80f3043200642c7802514461f6435686e10da617f4517841f0dce215442e87730ef2204c41887a70be228cc2cb85ad0c421c942e9812709c20414263850a804b03cc2c9858f06220e340088481004a112421682fb04321d1c3be83e10eea21543b987d3102620c42d98817059e17f455f42cf8d5a1124302848b012e107c2f88ac90b2e16b431082cf0d0a1aa43314817889200643ec45b38e8e112400c85b30fb317c422145b3866a0c9435686e10a16131c349869b0e3617f43108637157e26ac20f909d09c216cc8af89f88efb163c370844900321bd439b8595066a194c221850b0d26263a327c0f306221464435431184320e3417d8605089214ec07981c508920e3410c82fb0c0a14ec36980f30622289c51186ad0be228cc373843910ba1de440d87d9037624b2188c449071a086417d86050a7603cc3a3881710a61df441a864f062206ec4a443118da6025c37a8311217617c4493893707ae24fc38d8439043e1b142ea85971275205e36987750dea1b9c35386ab0d5a1c6c3198a6a8eeb1b4c43f8a7e8c9f205c36985f11126225c45184390fb10f5e338858f0b290e3610c82fb0c0a03cc36385250a4214342fe84810022009421788ab111e225c435889f0da60d4408586ab0dce214c42e877d0ef2205c3d3812701aa13c426384f7087217c445142cf85a60b3c1258257071a0f5c43d8a1f0e8e29621ebc9890e8e268a1c6c3d714c10bee45380f30432122c2408097071a0bec29186c70eea193a433c3ed10cd1dd636e86f507e21c7c38d886722120f0445c42fb871a03cc17d86dd0dea163c87e42fb84320bec300864f917e22aa1ebc87b13550bee10c838d01e6070c1eb8743038a29fc356891b0da60264010801101f623a442b835101ba27e437382e310aa1dcc3e982fb06fe0e248828a1a87af070c2458489012e008400888c5031e234432d88f90eea03ec42b864f0c12145c2bf88d7118229ac53f8a4707ae299246bc48b0cb6070c48588fb12360f5c48148c1813223042c988db11ae3ce43358f3c91af064446b48db9f0219ac7bc48c181ba038446048d7812e02540b78e3a8c9f008400880fb0132025c56e8a77122623842c7864f01ba3cf476381911f01234601284810022) (ReplayFast.packedGroup 6 0xbcc26c804d02012c1602782830149253641b8e9101622ac481c904d10862c147af804d014a4144392870f129a37c48544f4184a202226f8c5a903ae18bc4968262960b413441b8e910162210c80188371d2202c4558903909be41344d18725160a02d458e8b2116aa0b0c0e68525038d37360208dcc9283163c2bd40b1906e3a440be8fa3030a3d7c0618165209a02c40c7891303661c8482787ad216a20747a090391be23c040d2904b094a2502267c4cf01a537c62548df120853d0626f90849be3125c02888591c1200cc02e876703ae3f64418900290b31164035808a816302c46f8425f90b2400a058c8371d2206147af8165209a3d0481c84df01621c8485a9098816320dc74881851ebe01040be8fa301864134058825f1fb216a40eb8acd12571dc4402425f906e3a440c28f5f0082137c058825f200620dc748904d0506268c495425f906e3a440be8fa3030a3d7c0618165209a268c2ad881d216a1d9412f89829e8312a482188371d224134876826b21461c843d8887b13463d0431750a3906e3a44876826b02fa3e8c0c28f5f018602d405890a31fb200fc0eb876d21cf1dbc13150a3906e3a4485190eca1c3030c0b5814ca18b0cf4857c113022e00b2854cfd921470a0c801484384d609c442180a48e4305940be81851f461c847af509f92fa2b3284ec01b0115426640e90859346156a7dbc1d704c53dae2ed843e9e83168422b8a60932b0bcc4ca4f358b4210ba798c06b00593c4e280843e9d7b11342104e69828a0242726c00f017138ee51580889b9b18ac8788acc95c324b43154ab1892e01440534843809e3f6241bd04d108620dc489904f15623c040d2904b094a2b82558c913209e09dc25484ad2086412c0ce8fa302de02846e69002922712ac257904b034a3c0241bd04d04ee20dc4898f01123e2ac2489c4ad0142244c8254837a09a210c71d904f1c9a20dc7804e4d9c76413c25484ad2086412c80189131b9b1e3486d878f10f609dc4d1862f0ab613642d086651b9a40e42ed85a91fb2092c230860e9c7712bc6f8d00310b23c0241bca9d200516e60ef85b88fdf1fbc41b4dcd8b4222e422b800f0861365e0bd8abe9ad7163c2bc4add854a098a421cadd1e02210c607c1a5209612ac252904f15c3410c0388ab520052b7682684a915ba410a489c16512252b7613b89a30c5a21143c88a9511fe3d7c52c8e0895ab07740164ad18e1e156a421d04d04ee34cc69a884311fe382454a8f5f008e04e404f80a1007a00ec0b2816f20723f647d184150132032455f815b01f603e4382854709de0c0c35281df005a28ac1f581c6952b05d401c80a28b9b05ec54a45bd8b7a17343524acd89be1092421d04d04ee210a09ac13510c929560298a54959311c4048491382de05d47d189131ebd2afe064815c947f102451f4ab98062027255ac2af21c92ac647f8e08955b426c16e4aa58bb61972097c12f02760cf22dcc5b91543175c2cf4a9d855e02f20f4c1e90ec92a6603880be952b032407d4a8f8e020fdc1bb4a8b804e03e2543c5db1507118422149598bb6110a4a0d043111f01c445c48658482094c19e486180e202e242cc0bd01720abc0388851a09e213e253904284470194111484d895e43e2425c03d21c116ce01c85b290671b5c4474831812a439a415c6d72131175636b85d489eb1b6427a48298db242a2372c6d30dc91b9e36986e689ef1b6427b42f985c60be217ec2e305f9204e17689408ff325643f8c49d10251f1e3fc87c68f6f1fe43db47a98ff21ea23eec8590fb91dc63f887708fa31fc43e847bf8fe21efa3d9c7f10f651e763f8879c903720ac40d481590562052408c84b10651fbe432884c8fc7219441847e190521fba3b3c8510ecd132e43084ca8ecb21843b2468d909e1a32265c81109950c863f183208fbf1f8419047dd8fbe0c823b5c7dd064100363b5800c8ee31dc4006476d8eda00323b3c76700191d963b2800c94ff05f4053847d02b929ee025842e902f105440b4a778dba4422439c41510e529ce36e90fc82bf02640af415b8132056a0b0c09902c1058e04c8162888f105c223443f882e10fa05fc097017d1cce36e873286fb0bb41be437b85da0dea39ac6dd0e69057604c815c89af106426b40ab812a02aa056c0950159029604a80a4885b105421647398dba1ce2069c2f101a50c4e175831294df1b7c84f45e38dbe178a535c6b92139111620b84448883105c220459f8836167a215c415085510ce20a843288631054218442f882a10ba0f0c2ef03c102f604b80bc8173025c05c40a9812a02a2053c095014d142e370850a94cb1b4c6074a61882a428a2d9c167018616cc0514a5980d604e402384630115295619e813b149b0c0c07c4a478336065c19e4a43854e0cf22e2c5b70b8a1a920f2c1e501c528fe2088a2a944711e45114a3b80a6084251bc03d04fa16a48704a2b80ce28aa519c277013d28be20482ad05b928ae034833c944f108c878862a8f0b1fc43c24a23828a024e12b80918122003c0494a1f8e2a156250dc0611205285e239853c94270c8434690c50fb9085e127833c841f085c00a820e8177025c03782b10175283e1aa80f892b3256425284a72115281e23c808a93fb234431749f984b20cf24fac76f0f611f9619087f90fc927c601380fe93db1af438e49eb8092)) (q (ReplayFast.packedGroup 6 0x4656216842f0b6e43e28c9c2f303f546462e4887283cb07943b244f58876129427a518f80da01bc19e494d892a25328c6c6c30dda44ea8c5c1d70ec9462602a9187892a4616275842ca30704fc5155181803a084a8bfd14f0f8208e28bdc27704ce43040505179882e435a893c047224d45de03a833ca2eb13ec26b51738182058a865c6170132432a8b8c3f5102525362e5894ca2df017404050038ed202723b6c5850aa9090e02280a682071dbc3b640b18162090c0819163200545b62ed860ea2c7126414580aaa2c30f84566515f8f321e32222c5df088945163cb87ac83d307a4074504f832216ca53dc49514f53d060248f40a09703e436780faa0870fb42095039834a247a7afc0bb1126247a780c61b1d2318643524d3581f203ec367913a9a671b3418b4add833a057212fc26f03ae2b72081c25f020524c626c841f126203f241bc415092a1232081c1031d223c0441b9002981f014c07d48378952410c60784af209e176c41b904a981f02c42549043228a40e41218d331a6a3e8c7af8c0f0cfe185c2ed84430cba006c007807500e60ab4097833d213603e41ac8612a28b12542e0842f001e12bc8a24a3b892a28ea8aec29f22b7185c3388aa4a2a3009c1084a3b8b962782428ca3b0625040e230885081fb040c00980fca09712b48254fd98a8e1a92428c0b11a6634d47ec8f0110a219c480190e7953a0abc05d81a3033e224c84d841105b942de142824b00a6084401380faa1330fcc409494d8c2e0a144a64fd98952410a7d1c17509be122a46ed09911fd1dc602a88dc84871dc4058824309320114054828b200524ae2a186a48ee33a44121877112563c0403290b710c2063c0d981991f4616cc7af80471fb2022a85bc24312563c0474887711a6634d482184a7209e02ec48f8893031e06cc0cc8fa30b663d7c12c89c0a10b0194238892292573a4425490431256400a7ecc463048524ae12180b11a6634d4495867504ae28bc7ec82a92152118c0484fd9816219d430b8aa490b3012c0a288589257090c3b881650162413c1529085207200f4051878f0ede098c0e981d712563f62842c49508b229ee2e08a7a9c13137c210492b850a092484247218eca44e2121c243016224ac8798fd90ee2075c704904300e22184872818f053e1c8487387b09c13090c05890f31fb2075c70481851ebe00cc0be8fa3018642dc81c84df221d452e2e0914988da2982495c243030a3d7c78091492072137c25490431c120174019817d1f46030c05884af209e185c49585db0ce2196c32e83fb056a08a4541492b8162185c24c8675051643cc3208fd90b42075c4958424a293090c85bc0b12006213e14590ec8487213c1218071216e2a1c82750b780e242da8a2c8b9209d44b60eb912ca2731e1c0514243909e090c7048e9100621dc40b280b11e0212bc051904f0f1e1dbc89c9002a27b115c21751398c2e0a1433a9138909f090c7048e9100621dc40b280b11a6634d48218061109e413c30b84a91e0244f481c844d01461e1c3c588070ef21ffc21084230b42451414a8a1b010208c408f867122921974307860d05660ac4376851b0dd2224c19e806d023a004c01380c70626084a8a4c11f09b2174421d84a509e6412c2c785390be614da8a2c0b11a6634d433a8a9d055e06d40d1819f155944f6427904f208612a47808243227a382289fc0570b9610ca89ec0b10c2e125474880310ee20594051878d21b644f414a80570b9610cc33884d9222618f289eca9d034a129482542439d22090c80149078b7e241a884c3fb0e6942de20b846121ea12ac825491388c243d2121c0b10486410c85b8f012212244c43050b78486410c3b881651c1200c4051878f0ede02c4257904f0c2e19d485b91399fb2075c2ed865d053e098a85bc243208612bc82780b10cea185c85b4243848602c23efc8390fbd44d602a85c1223144b60519129a182098a121c4a91e0234cc69a867f225209541218893017202f403682ab067944a616f82d9081206d420882a7224702e4036833ca23313ac21951138e12156a888c46d085d43f630b894d8cea19023b8c0b104d6253424c8771008a02a23b8ce0921fa3f644a681851ebe00cc0be8fa3018602c424c826b03ae400c87680a92072003c26f910f20861dc47808861156a244e489904e8ee325340c28f5f04d643f47ec900321da40e426f81d7006605f47d180c30162126402e84af0ee2413c40286170cea10942d08640a21f01842268771100a108287ec94d21e602c2875c6170ce219024a6d0eb129a3a42875d00321d63c0413580b121fa442654e8675055e06d416d50fda09e43ac780826b016234cc69a84a7208601c443090e5036a068c0cf82a7067a091c33f82de9087210c30d861921f3138c27486a4a1d73a44607826f1fb202c430b826b200619d42549043216f176c12585c30cb61834107863f0dea1b0c38f50a9828642da851c7910139427e2248922a13300f42268a1b03da108a842c0490b860842826c67f0b861902607c4af209d268e363871e929b09bc7ec4843892a19fc2e08640906f112478940b181623c0412fcc0f04bd02ce84f90e08163400c82688371d2202c442184ad209625340ce8fa3156240e44d18b051fb2010c2d481d71be218bc059883d107e1d943dd87ff0182030c0fd84251ebe) (q (ReplayFast.packedGroup 6 0x47c2c081cea57b011485852bb8f624ae63b78266a56f062414380a4a56b0da40b88150a56703340cb815ca5630d5418752af83120292956c30704194aae0b7814ca55343740504427884e12ea837c4a1093e41ba8f9c47d23e54a9e38a88bea54b0b941f187e4a54708742eac5970ba9255604c854906e22552950c67d092213024d7c593135d278624789e0a53f170c24c829121d54a7624c829301554a6e24981daa52f163425f51dfa16a438c0a78261031e477a851c03d08413e1622d84be998f09f4315482988421e9e4118554887b47c40e74149887a20a47be81491eee12947c084bd8b1a1e9a21ec1491eee12947c084a91d8e20a47be8cc5198e11f42c681a50af202e405e857b0a0601bc1fd91f1067a073c20882b6829320a47be8cc5198e12f47c084ad1d8e01c421e845f123e110c22090e5045604641fc833d029202441298f56887b12f47c084ad1d8e01c44148f7d087a3e1472d849308b6110428684be9f0b10f46e884bd1f0212b47638031252e428c26c84bd1f02155c2c28f84a533170c31f443d998a12f47c084ad1d8e218403890e507f220a47be845b08821414663844304560cf427e86ed10523df46628cc70b2647c421e529782de3cf494ac19910c14a4e2478453085943d62ac90a3a146209a25ec8291efa163422d90f5097a1a0c7ab50f590523df422d841721ea01d4280858d198a331c23e85790aee0ff4948d177251f1bb48f8853ca51b105c22a90f4a51701c487b52898816091c16f5209a48a0282414c49d1eee128c76380710962127c4898f7909423e0218ec343241104b60878828824b04b418e8124a50f124c121444580ea11128bbc07322ed4a1624b842ca5070ff40b1528190be1b9a219c051086549fe09e80fca4fb01842268080a4f7092c10749f180a627c410a4a138b2e284a93cc071088149de37387e310a925564aa8160a4eb003c8c0527380a603fc938c027042549be1c18b24a4cb09e40514bd196922d4c20f8b5c979b15bc3eec3fd0e711b4e369835102121f72589cb1309722c425c2cb2d16820e0459c4b7f818600e4932815096fb0bac5bf8b85178e0e445be4bc98bb6197415a807115052e165bf838b07122e125bfc2ed05d62f345df839f16fd2f065e08bd1178e0e045e64bc1a4de2f241c58bc0a4df0e141cb8bbea4db00f404f4ced806e00d4676526b87c2028a934c97d0299400e01e9002a4cf045401652658f5e1e34051526384fe09f47e35261a00e09e47e8525f80ba02da3bdc77b0d19497683381911e19496e01e86a9084149662518ef2a4af121c92ac6df0dba196a929c05d010549460398442a49f014c07c448989061224198807711814936515808ea497004c007811c887b142c21e853ea4930114045524782ea4784922d0dd0aad490e2888440a4830fe415b523f8926029a8cdc1ab2336007c05c523d808a46c291dc013014d22fe45f80a2a473103c16d44598a8a06742bc4223809611641115237930603a41c5855aa46b1c542ad523388a23822918c8230ab548be3d98826a45b069c0e7413b827610440e8522b884248a6411855697431ca45d05227833202e209fc13f060203e28f0c03923c148960b79223807a02728d8c4992361488617e91570251487e10e82368c8f17e4108463f8c7e11fc3234a738dea15b4539521d8a8a057a112c02d1182089419e50cd8d3a1a5c11590cc8def1bdc37c848ca30f015422a9186a437003c00e8214a4330acc0d180bca42f114442552158d5e1b9a909c1b1242301c4872520f87f6195c53b51018d8e440424a84f0a41b194c39c520b8212482606f8126a40f185c32152058dea1cda901c67d2403124425e51ff807647f613e809ea3f719d432e51f780b602e28f7c49d016120c60be91ee83b7013c41841d983ae076c0ec91f68fdf1fbc41951f991e21f528d9d1b3157d47de11a87c38f8616ba8fac1a5039d439e33c90e6a3e7121c32047c38fc61f0a8f8c147026e0cf28f7c19d039147b60bd819d157d42de2e190b6a3d71b6c3064e918c8e190437b8e9095bb151456e51e984960a1416f472184de075c39051e78ece1e2a8f2c5c121d5478e0d280b8a3c305d404e51df853e02f23dfc7bf10891ff613787fca08f128c82341f783ae07da8eec62b23b742cc04f5047893a127c250904720023bfc82291d9834a2a728ebc1a50af5475654e82af1126104412382d492cf105c4b350d980861f2486c51d38036023a8e8c6170cbd281e0a08a06a39f43440fb51cd835e02e28ded1bd0299472e0268497230947262a1848ca38f010c2d48424a38b14142204951806e108404084d912a1470e23c8090925724ac2464a7b88e229ea8c2c46d230946be27591aea383246c1fc896aa2e305848b8815c844701ac2218223088146fe035841708c643d28d6c06b235946f60058262a3771f2421151b981ca001c04051b780e2244e20b8912a36b0ffc16e51b387ea0582704c0411c1146c614580a8a33706ac2a280b9017a123400d82ab2336058a8d7c455085900363d7800ca35b11944ac51ab89b21ffc21051a98f22028a8d3c33d027e27024fcc24513f1290e05c8a4321c9469626b86a4a3470d5c18947698ed2028a3cec79d104d46861fe8662a33f0ac4159833c94870fe4521519d819205828cdc70306ed1e063c087891571) (ReplayFast.packedGroup 6 0xb846108cb319aa34b4188804701924c8c09f8a2a83f312a4031803d05d20b9c23981f9187a01743b28787013e164c90182771abd07e6031847312b213bc4c4803d05d20b84173801b001e016c3b284e70f7205940fc91770cee176c235847f223507e617382e30cee176c376860b0c2616841188361049e0d540fc80f9195113be3708f6a80c7128c0a88989196e3364064806302f234c498f84ad1ad9018e27784e700b6018c4ac8d5482a305bc91284c702a113be25184ef0b6e05e40b7817502ca112465b8cd91a6204e402380c911ea03e426c830724b609bc67945b782de05d40b28449007a0ba417385b70eca1e1c3bf87fb013e108c2518cb719b2310c06489510106014c0f68cf28b6f018c02e8461187913be27784e72446262402e8787188630b485a849f02a231249938c3089df13bc224848b2446262426c8787216a05442db88f508c632ca47ac047027217322dbc46319a9054617482e502a113be03184e785d20b9c01e91e7244511ae47a865a88a7012497a4103894635e42298d4d020631cc01e82e905ce139c91187870eca018c6b1805d189e117c23592a11b19139e2738ce309de12b40ce8d8689df13bc66184e719c6059455f8545095a361a273c10318e6114c6a6803d05d20b9c2518d7909de330c27387650f0e4892273c10318e6018c02e8d63189e117c02384e689df040c0ba8c7289cf3094170816502de05e46718d3b01924c8c09c813f1456022a235c2e505ce45ea229c453189e128c6bc846b091e040c71d8c7288a7040c63982e905ce017401884531986479c8f0445380aa040c639803100ba128c6bc848f05d20b9c25484ad0eca358c6c387872526114c04e84e709de10bc0b785b719c6150c8f645b7984a0b842db4989807a0ba417191e109be2622956c0532559458601e916123c14af61838ad5025e493a858c2e705c600ec0fd4e3b809610b417482e309b213ac66191e1007226260ba89890f151fb626f91c68207040c2518d79257a124c62790b101560174017804d0fda330a68fc49703b51fb617482e70ece1eb43f64cff809a061405247ed85ca05940be932482070ba417282e704d6347c3f68c4f00ba38ec639828319fe00d408182669c7709ac17482e70062479c04f493b8ede4c023f6cd1f0fda31cc61282e1127633fc998816502f205d40b78d3b1986338c2078139008e03240e3813f2646065c4328e3a927709ac17282e705020a1469d8d8d04ce24ec99953319a3e1fb4639826b0076028c3c7876f04d60b9417382668fdb09ac17282e705c648f414382831b1a34ec67f8267266a1f2c3e687bb0fda07ec0218d4d1562059499853358b4216a46a6849712b54cce17282e302f24cc638a83a4a64b260c671532382fe0dbc0cd815a826b4c8c045813501194c8e034806721522194048531f833a15140bf815ca6230a4c05450d5904e1e448f0505989224c7a1f0c3e11529415e2f1860ea09342a4047504180ca248a805c1a313f13c260258471218d383e7848e0f1446402a7b2c29721d93a563dd87ca926724cc74a90492082126487d84df1ec9414623992a09fbf128c0584f099fbe02c47848fdf016241444309324a0a33f7c05881a526453f7e2c98933139e3a52499d049208224cc22890510b2611249884fa989224352499d05720a2164c82b90511f523f7c24889329fbf3ea482b867d20a13ea682c933502ca41248208a371fbe4cc47b2805302de3ea4064813d266603ea99ad05720a24124820848b200616842c984d9209241043928473169e15345e8533389b209dc92d505ba1360b7a82bcf09093e128482b905b034a2a748055331a0923e8c820532f89b2496a996c50108c23daa98dc071150d24fe20c893ea61f11b449349e188d22782824c46d261e02c4996931b20913c262518f08a637127c82b928d0a0201c47b5931b1e114cb698791ee93c317244f0530f88ce4c3a995c67b09814ca632e866107fa187c853511980aa4462993c54523d94c9624e9048a647127c82b5321892a1154215c5c108554c7e34084c0a27f125489f51cfa39e108a98ece09024d4c6e257905aa633140429b5317809a02b2987d30f262b164c26253138d0613122dbc5b70d494c46262930f8d06402a986c3b521314c2e24c80aca61303240ad4ad5882e01d456a53078a0615e2982c6b910ed4c0e08c81b0a6031e3c04f52ff8a5603e211cc07d04714bf610d8234a5f71ad443b52f986a64bde364913aa5eb092410852f387f61ce2978c3c70e494bbe1f9865ea29b1af48a652eda1c609928fec03d23fa0f848e352eb813e42b685681faa5574aac26380a08f0300c402e878101054ba603e912ea5cf11744ac52e586b20c4a971c16d06d2028c1d287ed0f1945f636780f722f94b8613b80a29137227444d802ca5bf066453f92dd803602e296dc45b09890c460238310a5b3011495752d78116181c04440c5818a04240a652d580e200b23edc04f0fb54b4e24990faa5a3013c14680a8a3bf0da495a800b23bd4b3e24286628fb70a34056435786ae0c3a3b5c76b0d721f6a839d07320254b3612c8090a59701ac04652c9855e4842963c141012103c636180f0a0e71a0c8348679094241ca81ece9b04e640f2962c72916a11ed600787b4a587117c0358442a18309bc12f90c115294b060d1909aa57f))))) (q (q (q (ReplayFast.packedGroup 6 0x47b46104a8380e22a0c90852af851a4aba99fc6e10dba15f299ec0bb24320bac1a98318a6771624389836917e94ce6022847920814cde4fc90a901214b360a292cca66b128424e849f1d123a0474292f980e24be2966d2cd1ebd4cce2c484ba8dd70cf410b86eb0c194cc609e9325830e0c1c07e53118e2a05c42ac5301a36e3aca97cc501034a163c2be84470cb202fa97ac96108d50546376833c828701240a18150a5d71b6c29e52dda5ee03f2960c065028a3d0295ec3ed056d4aae1b483ff0745242e211882da1e218ba3dbc1d31215162e98d8fea832b382440090db0f321fec85a84df02d6030c6148c4301ca155c2ad80c507c61c3c0ca858b0f6e20b240cc027249d137626e84db10314a4e1f8873881971394065492b92c224aa942c6690b5209c4513524182e2477a914c49d2041488627d86a48e071c0c1bd40cb8196313a90ac1df0b3d2de61b48b78a4171364939517d809e45f28fbc0710942127c4898e30a3db46dc71851eb8e5a1c1a06cc0d90ec916be40885aea3d320e442d4e75a63639d2541cfa704562a0a86cd0d92229479e1e28212a39f200c43d86309abf16a46af51cd8b52289a8d7c2eb05de084a8cac49d230b127c80d517d851a45ee0c580a4a2eb0a6474384791621454623c8614a237168488d513b853e4452893c479224d060e0c18160a24716841358a26a2370844109830705350446088833ca09311e4824511584e23eda620c451089631020d5c1ab25ba058a887c1f70f7f1efc31751079bf6113480c4217847e085a863c0cd02c542c62ee9106a09b0bfc0584fd98192060c9274fa790c249049084cc38c2e330a780c09700ca01244604e3b855602f41f782da9be3004c8a84d8d85d60bbc10a4d0386d23efa674c03d02de332c66ad0dd0145334603691cc999705bc2ac4cad8dba1b840d2857e87ab0c1c0c3840f07a9325623e84870c85290e0378a42991701c4430819f1485321e36f86e100e2111a640c17902de3e9a4f8c2850cfe170c1258269041e0bac4f84c7d89be48a4704424d807a05b41b4824c98f30aac0d180be985338244be90e09843128460fc49d1c4530762c185891c6530662078e0e93e327c4607c2a705560c64503c41104aa0b7a4f8d0e5017a0b6403692c0938304e44e04951893a127c70f4117855e306c90c86170cea197c08b83e18d3a1cda0d7c3e11c1104ce03681af0a06031c099811c89cf1b7c2234085860e27c4107811f04620212173c67f253109861238688849b2544051406380c609ac17282e7007a281a097c1ab0171018e1308063025e321a0a8c24d011104be09782611a0605440bc819923ee139a49dc449226104be13082e1183e054449d817f0332032405c932300de0c64097840d038d2e86064818300a60c1c08049898a923f6249dc989195923d609e924e82a3054466544c1a1b624da130c26100c61304645803d04e624ec47a47b9827a303a260c26100c600f426085a10b862e8464044c180c609843dc8c95092219fc2608c1905c247cc31f86410e323c040a8898918fa31e4068818302c20dbc1d782db057e088411584730c1d1ee613084c109423082260c67f04c21ee424890fd19a2112426047b980c609840a88c7d131231e43dc8c29192a114460e8cd180c60b9c17185a10b8633446404c1d8192060c33f82e323e618fc0b083b319aa2c2c1378c809837069405e47c3802e00ac106468ba3e2071a130c67f04c11a2617f820e863f1b3489d43199126448a174c6e102320cf2134c6df23d509861348319063e1a2434582e50c421f0c13482e905ce00f46748273013e1e1c3b2805b21ca00f4139809f0f1e1dbc17282e7053e09823e1c1e30b86092c31f82d90556204c5868b09166e1f0c88a4269983648e466a82e105ca0b9c171803d053e0aac20782df0462363460e826904de3a540f94d8d881e0b7c84d806d0171306e91c82e10556103c0cf819905be426c0a88c1a99ab170c66a824b0c7e0ef41074117855e185c92a8ab50cbe0b6405e811707fa426a674c2e505ce00f4674826f140d330e2ed8cc28817102c16f447788ee4a82098c1311381358e3948b6c99a309bc86947b980c6358c6688c8b0cfe00f40bc809d0f1e1f8403187b919020b9417185c30c7e1c2413983a48f7300f404e878f0fc20b9417182790f720e946c3c5a11af31c2431f4cd182a20b94173803d00ca02e4872829f04d21dbc3c7809f04e606646684d638cfe358a6b6c307041d358e12b8abe9abf010c8e74d4d84e64b8a69dc27f254d34c61a192208e4300ec3904d2d88da4652686c037221d02ce02080b299e709c46f847ab812e1eaa671c16f25552dfe0b38b7e99b30d0c905484d894e2132244c32f0911335633f91e899870abc8fd4cb7850a4132566c041159932ce24c9310995301548c24c9f892602aa639c3452429313e2a09174989301548d74c4382d6260a618c3bb22f930b61de92f8984b01449424433892e10ca2dcc61d0b7130860818c9e97430b9c171826f25d52afe20782de90a321441074a07813e254695c878e8f7300f413c87b9013d23d617282e704e6099a3dcc78f0f7a42c22dbc251012113be2c28ba080c7018c257810283f3014c95e413f808e281a031c06303f212a423b8151131204fc273805b235a32cc02390c71a1904fe0b28179235a) (ReplayFast.packedGroup 6 0x49ac029803d084212ec26c82f30b9a4b8c76a51ab88c245b2181c24b26ae014c09e83030cda4e245a584610e2219b401e91aaa7132d2c2309046a3574dbc31691ab194b12747694303827a092c5118dbf1946329490b84a124b6168424e8f2f09b249cc78e8a87145e0c0c8bb538787f206c29c2c6670c594e0e9938f02a70316a49bd537f946e12bc7fb537d946e3fe289dcee5268644ea9bdc667144d44ee772862122760b7416c840f05394de66df8eed26ef16a490b51ab8b9a46ac41f537591fe218c8b75373895e424a9b8c2811ad90f567929371100621ec31687090e220f529b8c053007a108425d84d9060e17340588ed526df1c440b688bea6af103c9ab536d8e2223829b5c44926d3092473451a9900a05948d45269a22a3fca05bd26904d60b7c16d8231053e02da481c4ad1fe51dfe01e91da816f01743c0890302ca1dfc0e68793016d49a601e88ff00ba1e1c3c587930ef20204041811f046249a21eac0b105020f529b3d2b3213519a6334862ca6cb19a431553639312058a9b0c5a108494d7e959837c9517014c9568187060e04f454552cb88ca4b2a935c17924d54d665118db6a6af0a0416f4d3b82f234ea9a1c23103ed20660c3830710314bb62e386c9041d166630a86130b32173a934c1cf05ba063c14f925ea417128c2579078a27316a4317510786d205b49769138816f063c05b4fd989be3742495c3071fb10c36374830d09da1b420b3c1670139212e33491dc897700f421190a30b42482a131ca371bd906561b492ec828701940a18f5e827f12ec09f931b236e49a209fc4bb204a065413b84bb204a06541318fcd0b5228dc8838065027e45847a84263832a12ec80c8d151a26026c20e80972582441c253902704c616e4252801b001e007c811849b125606bc7a84263832a12ec80c92c1220e37ec030803d013e1e2c3bc878f0ede12948119355053e098c0d781d310954d060a08f409097212c7a8523589be48d21d7c3eb075e204a88dc1af1ef9212e029809b1096446c48153398dda0d9296fc1750e1e22fa966c44d14354abe1e081ca81b30364040524b8f161ffc56641df8836077c016522986a21b9a6e6c2eb01fd1dee3bd82f8999b3e8c7bd4a4d8a06492a25dc4bb08a2112c9a084bb089206540328dcd190e11042828311149a051448f8091031e068c0cc8ccd1a3627e26e6d22900ca12ec2258449032a407480f8669062229347a78fcb0b5209f46e65229a63612ec22584491a22343c9664fd185fe0d9225dd2af097619a433690350cda4c6c91444bb832a4abc7e88277007a027c92d89170f1220342a684ba9fa33f4496f931b25f3128470052df9fa24d0a957c4a1093a127c818901d25f240aa8becff1236e3fea8bac35306793f460ca8065028a3f4485f8c8714b2118c2208861149a0244282818f03460664666c9f919ce09f466650bfa0724652666cccd0b6632ba7e8c19525823f4404d91749c9b127c84a4d17809242fa0cad357032a112468b93451c9a3d5488351238b5202ca820c04f255d3d560388443242208ac7d34e4d832a11249ab93451a2e4c6c8834a4d809241022b2cf5525bd065668b81950aca3d547ca4565832a4d5c68b92df1f2906565268e4d032a29344308d17204e129c80c4195a6ae29349ac8d17015e02e400d9123032a3d4409e8185014a071c07c83b9052d06560208195185215949a55123a6ae293405c806d017648649ac8d17255e02c438a933922fa34547a891f122460cf2526cd17033229347ca533982ee211a526c18f26ae345c526804d26c129360d28d17149a49a681184ab204d29360c793571a2e02ec6149339006e45f45268f51030a029414b8d150346063c44991f10602103407c80fd03a2030426c858108421fec40090b521b6054c2aa83670e120f42526c18f185245f468a8a4ca2fb0bc49af4a4da67200dc05d81a3031e224c8f89361030a45f41818a4d01fa02c406084d902e249a4210536198523d429afc2eb19724d7609e935b830a03e2526c18514994ce699c8dfaa6b3345c81253579a2e3a0a9aac1a5017d446e118911a925704f4065892b09da0c3407f53358cae19643064d17a66a345c224845108964d54007804523c64d1a9aad041268337e498d934091a34d2491790e08c6323443185353a636387a9a2c0452081345e99a8d1726894d4633491cca69f127c250902c9a2f127c68b84a1205a46dc24e901ea69b160c9a5ce0910464d22913c18f10c13d5600792269a2f3d5468b800f009e478c872829f093e43647e74d179a2e3d52891c1852695345e8918d1700e24652891cd1700e2448c3369228a24706942c7933f243202ec68b8c1b053e01c400e80372676448c8f881c9031212748238fcb0e2a33ca99dc49d1a1d448e2c781a5017648648f88319039e43a499e82132246083268bc0bb2432478c05c818f033e127c68b4d19830a074268bd2df1a32345c7cb831918523d4c0c280a504d64cec336902ea677345c68c8037144e16842d48fcf14aa0c0c10b92709eab4cec007804d0172063c0cc8f9918523d5299dd2df2676127c815534b8172006c07c8353038d4d2626f816b0aad4cee05d8d1b2432347418c91f11f3206942c781cf081a40cc392900722064cea9a2d33526724d149a3c49f1bf94d168db9343893a37e29a0c4a1093e)) (q (ReplayFast.packedGroup 6 0x1614674882909b2127c3dc82af153a2ad405d867924320b740cc819f036a006c66e89d71e711ee67df8f7d02f603243dc49d799b6295221ec25f0b32092c13b843d19f6275c6de908a93af097c2cc824b04ee10f467d803d0cda275c14088e10e22415498d904693af19b412f8599049609dc21e803d144e16843da8ab50ff21184588443d807a06942c78c1b13ae10f416185a1039a46a42114cfb84ee1664125825f007a199c9bd85a1087a06bc69d84a10956492c058443da3c606942c78c1b13ae003c037933f05560b0c8d7843c93af478c0d2858f1836003c00e806f267e0aac10682eb10ff47c418c884d882247d22ccc03d0e1e09dc8ee825f04ee275c2cc884d1b6a127c67d484d9fee12747f845999446097c310841d236e4c6c643886108c209dc42681a3033e45f443f86650cda35ec84d8c8b082216628bec43523da45f49bb908a905300f441451db8d06476a97ac6671ac5492e9b88f78a1e343c431451dd8b52242a4ebc70f007a4dec33385a9117e05940b784ab0f6e12844eb8f88a3b70abc54e83e108fe432426181bd265217dc16e43e1855e306c90c925507c2197a6dec2af183635cc6b790e687c30f848734db599ee33d48734cfb855e306c67c8cfb21cd21fe01e8a270b52127c7fb484d807a4dec2d4825f236e12ac3dbc4a11fe5097e89d825e8eff492c54a43d3833a239215dc3d305760f3230ec8ff02f21306260878c84c71c3c9c2425f84c6112412f861d0f6e1dfc6c08d8326d238b4226907b0cf2092c523477f84c6112430e93690f6e097c3bf887f095212b470e932d1c4d1dfe3db82770efe02c4388884d26fe18ba523c5db150e3dac8d5861309fa171c376896123b521363db877f01621c44131861d04be09dc2d0841f11fe092c2dc844d016219e413491ab0892183c2ee86150dda1ba43c7876f109a00f43c690db148e3dc40b9855a948f014c10982f31a9a3ec4993907502f224da426cd57004e074c133836706d23ec452393628eff1874125825f0cf24d5a366c4a31b6918763db825f04ee098c310803d083a288c4268dbd0d9a38b422688ff20f61e3c3de861c8d9b098c13b825f0f6e288c426877e8b331bb40a386150b321b341b2461d8cf211249a18f6b0dc22a1c2ed91ab0c261bb437485cf0d4218748edc46b22ed36f651187b704be098c6f69373089a3fac681d32d1205213633c84490b4216a46f68cf719ea11347f585db1ed646ac928860b09fa426c37492f48f6f128c511826308a2112c12f8db5265a19a624f8db884bf09dc131844904be19a4426909326d238ac47f878f10f61c3c317803d0cd22134131844904be4da471582771e46424c226907911fe1c3c3c690db0f1e1dbc12585a1083e36f405887b72666156a3dbc0530f6e4c9c57047b79a063efc13387b71a9936f612582810f6a244c570c4ad211521fe9b58db6909b12bc426866904ee00f4792866723b921362d084af0cd200f47928667109a34ec058484d84be092c131844905021ed4426466984c611443348a231097128c6de466984c6114413b803d0946212c8ed86689097288c3878dbe84bf09dc425825f1fee16a4849877f8efe1c3c317425f909609dc9c5938d10fe288c7168db70cce2b8412f538d84ee212c9c585a9144637b29c5c87f0b521dfc31586671e4a075c1529389a25223fa43fc4af1dc9212e13b8263007a114442593890b52288c71c809f0cda21fa425c277007a212c13184a326e54e265118df2909716a4425537fa16623fa9bec01d002a022a9bcc1a70af14dce7728451144636b2284d1770a12111a9a5c58926951f662c987d88c53199c3145333816205cc7be532f8dba19828e7c589199542e61d98160951719b499947838e1e245a131c27704c50c0e17582ed0799098e89d8a8b0606098c251937c84c72a2c18184a326fe00f418184a3151619e451191cf027a4cbc058840f030e071c0c790b904621e0c13150b985ba0a7c9b988ff2172497a9b9c4a304c54cbe251871106fe188439284a9146e2d3c2308feaa39f128c0d78a371e892a2e89d8a8aa2db11748b651b58e222daa88dc0c914a92a2e1258303236a19e42519373239e0a0454584a3095e446a905c1af1b95473e3108725094602c43888b4f08c212a490551b584964d5c18186210e4a473c70784a3007a06bc0bc87151efe2bec8da817b1f81473e12593570c421c94181803d094602c4388938b271204f499791cf26f14cbe029932f0b994e2e2308b4ea71306bc2548f70a6f312a47d8536da20e3f028e7c16d236947362c884c486070c0c89dc68307ab11cc98a40938272024a181c277060600f404d83d51e4a3b942d487cf26f6200c79187bd0ede19e489d43d58606288c01e93790cda0f5433c8a270b52128477543d594460c0c9bc866d007a47341ea8461169512ee2d491cf0f9d0f5624e8ee2860709dc18183d50cca19e425d9216a5c71c440b988be897700f425d936d27160a04250849d1622118478d43d58606092c511935707aa485e0d78ec0a36b028c3c787e1220e0da414f91b507450f56125803d07aa19b49b6938887ab36fc25d92170b4212748d58f1c8607092c09e83030cca19e41ea803d0976289c97185a126e24e2e2508f06a5c71c44935c03d11c112ee2508f2e860704f4125803d26ae0c0c79280b10e22) (ReplayFast.packedGroup 6 0x5825bbc4610109017e041830308a6017a55fc2570cfe0a2455f4453807a027c92d878b09b21ffc21185a116ee095c33f804708f2050489386150036007407f918d050a114a5bbd25b09b200f404f878b0ffe108c2d082570cfe0a2431f80470282449c00d80ff079203ea4ccc1ef1a991fde144863f0e323a4202fc083096e017a3bec4730b1a480a25bc67f07a9100685b92dc810300f40bc8cd50a11017e181925b007a027c3c587ff08461de43c38807216a020c02f84011b6e3c540308a1b09b6020425b84a51e3d12de1a6806101aa4c9c76a816f018a049c3cf9125221a13d410e84a71055100602f849f027a19fc25b8401093a3c5a200c03d013e1e3486d93270802411c3348edd1332411a334c5890e26156225bc03d013e1e2c3ff84230b42496c26c8289030e47cc31f80fd0766467401e809f0f161ffc21185a10c7e1c243c690db08022e0c25b8558880305bc652405f827a00f404f878b0ffe108c2d0878d21b6496c26c867f08c2021402f8f1f080202c40bc8f250a131c4c49b44018512061c8f9863f170203f40b783b3233a3b5202fd25b09b204f423080850cd2496c26c813d08c2021402f8401093e05e44cc8ed702f62bca200c49f1e0502162c7931880bf00f404f878b0ffe108c2d0877924b613643c3867f01aa0dfc1448187081e021431f8b77170203f45e7850907660d245e583d908021fdc3d1812700be041c3be81e70ec9266601e809f0f0e42d43c7876f256a0da44cc4c8589423ca2041ca232276020c181825f190a128c7144c85807a23fc3c587ff084616843bc92530462097c64284a9094612bc83b91ab211d321612f8679094612bc8474083860644ec0414bb798121d5c5fb4405853e3eda041c25f1e4200f45db80a3080a1e2c3ff87791e4200f421185a1010608c42508f2d2356127478c4bb7a276097c790825f02de127c76c93271e4d2ed6389855c860709cc1814aa982f603e2499c4a9095a4112181d13b0605240e20787d88607288c18146e58b864dc22d5cd790ab10c0e18186e50162128c135825f007a36c478282e70e1216ac0b2809d09161e3486d85590b1224ca2d5c25f1e0a16ac26c813d216d1b9618180b109461b9247ac26f1bcd1e061378fdc8dcb09bc77045ab891605bc767849f27050c0e181826b060e092c029820d004e061c47a43038606400c2d584a302de09bc7c49327120516ae801826f0a133b945da9327093e3b9a202c67909423cb2181c26b0b422edc18185090cfe18fc384878103da16ac0c3840f15e62bdc5748af10c122be41a5875d0dca2aa42024781830e103c8b7450984be128c3c04303976e09ac8cd867f04de05942078a0706060b6c25484a3095e12b467b8feb1fee3fcc2ed82ad0a1238925dbc25f1dda16841358bb70cfe47cc1378165190a320c5da840f01924acc16f932321351e067fa8e2903da1e028cdc25f23352ede12f8bb6a2df45bc2518deca2df00f404e878d21b61e2c3bc87870f2645bc8d4811f031e072c8d7c5810ab13bb601e809d0f1a436c2d0826b176e19fc31f870904de3b9477685890ab1020e01e8dbb1e42286c041849f1e32016c4898f26a353017492f8083053e08c416b519b84de128c7fa518381961a925dbc26f1dd12ed60b78eca97672ed45db874b176545f6023808d230602420d6c1ad129145d61f8865ea23711e49634e25855238926e6c2f11b9942c636f86db0c25425e17582ef0419413623a92969c4b0ab419e4dbda1360b626dac473239935a642680fe99f71604262484d85d645d2042c28101090f8603790b086cb244c794425f944644ec12f884d24220f841b28c47988e41ec2268e2c988f112c2288e24909b288c89d825f07c20d941578c472126213467d4c47889611447128e39236e12ac71947c98b52445474a81f687c3097c3e491db04be1f2433c82af1836484490c836507c2187c39b86610dbe439c6b4849d1b011f2689d87c906ca097c849849d210e46dc24f90968f9344ec12f87c91883306c90887f893af152c24647c9a2761f2413b824b04be0a7c1b2862101361074620935713ae311c2508cfb89564232623c0970936466a620c24b06ca00f43328a270b4231049b884a1035e3dfa620c365007a34ec7074c3f9866441c61c49d79c1e00f4250936c8f9344ec14f82770f920d942508ff88f931f3c3e48fb690ff05ec88d459988b6110a21ec71127090d9689d8a2304be00f421e844910fe1664620844d187e4c6c6438861242249e46bd81990346067c14f82a705d209dc7df909b23e2104437689d7220e41341b24c419c56311462390e6987f41e452acd5b1aae439a4ebd31b190e218490892791af63fdc0d1819f053e0a9c174911503ae16a484d91f108221bb43e583650f76464a2ccc87f087a288c12f844b08a2166424f89d68b33163c2cc49d7a6a638c243fc4ab087a21fc12584a104be213413b8667144600f46b78d731c4e113483a88611916066420886ed028e3eec1b2936f20990986140826090ff199c21e8a2304be09dc250884d09563fcc71385a9089a18ac83a883d2422438c14f9268909b288c8db87b91aae20a62268c448f73306c155858f034a4cfc8f1806f10fd1666228844b1446478c8db8c1b19a201bc6208c3f05560cf48f8884c887b097c2cc824b04ee33ec38781af087a))) (q (q (ReplayFast.packedGroup 6 0x12ac625442980aa015c028842918ae32fc655826f176e4dbc224844f15e232d25dbc055195d10a65db800f00a210a46c4537385da0bac5fa4d89a3c631be24f8c6e885310a4007805723c609bc3f8c49f19f110a69b98d89085611b4214832300960cbc02b825b092a0144008800f0d3a1a8c17682f126ea4dec3f886170ce243ac41b9369052a152c1e5819902b54dee350858f26aa06942be90a12352195c24e9377894235929bac6a1065e1a8c198850b0a224d5430886150caa178a6c4c4552642003c26c937121ee2a1c2508d88a6e7003c8f1936f0892113c5788d5d085613649b8c583248d2bc690892790cfe170421585110a1a18541608af0a6df003c8f18ab50fe2484422a8b1124f20b0416285c10856144430a536d8b8246a25dbc05700a231c45db8d61893a35825dbc861176e063c0cc85b319c14dae2758100907320e43ea4be7812e2f9a9b4c4950b8218f24f5c28f0b8627aa9b2c9ef070228429abc7af21c14d4e17682eb164b2c94598838b16894d466198c2f06d20bdc5f14bed812a2fb29a1c095082a014446053338cda328a994c28311b93bb60eb803f1dd92fb60228beca4970a0c027924aa6330a1498c4f3188a2003c0238f31150e12bc628531985de0bac2e5821497871884350869505d6078c17b827b0b52173c5e149b385de0bac4d94eb788a2017a46ec2491d6d193e3c4864f0f0a23728fdc4d90855454e3368c76a26f3cc461d844f1a7d3cc6228915297fb09bc1398cea97eb0bdc1b48b2297e70abc30b91fa97db0bbc17884171e6106ae2a281aa97cf019489b4be185da0bac5f38be117ea0e045f64be185da0bac1c2839717c12f9e17682eb17ce2fcc1c58bfc849b00f413980a3049a1e1c00590b525694b76144824b0b860b9c1e4820ea16709f48ff90b326c94b1e85a92bf84ea020a0c1c0c906e2060a21ec27f08794aee13b88e08f2b1e5487052ad84e218aa942c5a922c149a62e4926580aa13ac2368430a4bf014c140824b060e497a89ac495226944662e584952231497e08080272559494e12585c926e13b5e0268ed68dcb092c372524b8496425a8a4c5a12291485e145826d161522ae13688aaa33b075c8ce520b89b230928fac85705ad47b62bd850d0afd35e66bc878aa3b7199c8ddc70f221546be2e4846d0c29210e421842aa35311b430751a781861c823fbc4950b8219fc21584e30fed10ae24a846d0855467606183690ece1f2c7d4519b8ede45ee13683691f5145be13e877e8c531c3c314508580964212896c26f225944de20a804b118142e62378310a16f00ec93250ad84e209dc7394fdd930a07bc4cd4fa983ae099a799c16906d23ca60eb826d2576260a776c2f703f5102e144840a9dcf05cc17b90ad01453b5e143917a9983330465f833c8f93010c13887c89d87010c9a84ebb80864a1262dcc5b18b20cf275bc049212d3a461368c609bcf010c8dd8fb69af31ffc2124ccd89422f6e24f8eb286af0d5c04848b38d2622ca5ebc6e10a712f2e0bc8f32826304c48d34bb784de33f25c1c31f25ee18fa589c16302ba05fc1bb4af196262c62570c71b079d1a5e34b91368f0309dc3c04999830e0c1c1e648f595ee2bc43a58afc909308ec6f847d9878a03fa3c9c1870fb11e0613987808607083c6f890b88477091c11d833c844b18fc3848fa90b0215720ecce091002436c3cc84df1852030c9a4818f257e039202fca2300bd0366068816080f70894114833c80bf44ec0ec805f00f6482c181807b007a076404f878b0ffe108c92d805f04be03643c9430380f6076402f921680f7128c0ec805f0605001e0f9800700f6038a06cc6b7013e1e2c3bc80d90f0d0c0e0d7849f09423b0c24e83031d8d1e9613988f483b33e8c0ec40b7864e02da0ecc1d900be128c3c9c4a9095e12b40a48f71265a3de2229cc4f0d49076602f8ec104e6076475d4303a65a3afa0ecc05f03b209ac24e8ebf08a6092c18144538cfe103c22982d70f4a1e4c76447a58b1e127c761479388c219fc6048bf7176e19ac3a58c0b1d8e3034156932d2409114e2c48ec8860709bc75b41d9a2760c0a06cd37500ba494c1a681d901b10c0e02f830304be128c666430384be017c7d18ec481070da44cf405f80be020c181845280bf020c25b805e816f0c9415f405f8106017c1818b83016e496a200d1ab05822a9205bc0b709b210042548e1c880304f42308b771c4e38b404080b105122c4205bc67f007a4dd447f811f0f1e1e1c3c5925b0ede1e4c3bc87ff09b2494c21185a1179602c405b863f050a100425484ad1fd641d40f393270cdf099c1b48fb0880308c408f8b77235612bc57040b78e1200f49ba811f11fe1e1c3c9878b0ef21ffc21185a1179602c433f80b7095223fc3c3925b007a1e2c3ff84230d6e4dd43bc9253069a42d406a825f20f605e40409075264e3ec406281270f3e1e943d4910d1092217c27c86e7095e19bc200828513323faa200cbd317b6146c5eb40b78e1200f49ba811f24b623fc3c387930f161de43ff84230b422f2c33f9253046209a426c878d21b6118430a860f0dd21bb42ef871f08021a740b291af24b6136401e9375023e14dc282833d081202da652c6bd0e3d2f2e33f803d24a608c41448187081e46a40c784a9039612bc256858f20ea46ac8454b838946017a5c0c0c902f6) (ReplayFast.packedGroup 6 0x42da641cf91202206447784c6fa3ce084262dc6572211316636291690b9d314e9319260898305d454a870f098131362d4877e989726bc8394c3f87da0fe40e742bb864a101c1f982ba942f00f46bc80a2935f09f47e442bd828a11d40488593098a0b2411089af0c0a19dc2f88a170a7e0af496184cd2072247c0cf850a935f0fb41fc89ae9867126444344c788ce131a60ac4672415279e2339130898f13ac4f341838a92060a0b3c039112e131c0b34c038b4210ca5ffc17724692ff609e808497f705bc55c4be18062028a5e4c109254a4a025bec2f923f208da17ec34301be0bf23f7c6d70b2e1fba59bcfff04f23f22594cb29166e2fec3a58c14966f1d243b08c0296531d743ad874317fd26ce02983070429133e728816b1cc1055630c859e8227149c92140ef8226055407784ce933f01248c0808e8ad715ac24648bf830a090a3e8c49309850456269811501a51ece3d987d1133d10a6251809304be1e246474427884e128c0498ca3190619b44068c8d0e2205e4049910b108a1e443e88277117e2ae400280391856099c63d8369085231fa406c0930c421a7434a82ed05d6103c1408ae08f13015c12589b2884f128c04993330126097c2518c8f094247fc24e8ca10f1e1e24648887b101a115c45c8cc7084e003c79a4b09893a3242554c071088510a602384288fe3061c3f84a998186075c3b387ad256910a617582f102722aa2006c1d706d200fc061800d1885024e21480930cd1222e24e8d3e8f4b0bac17888ae8cd3342424f8d470946323c8db91d91a7e129c6a74093911610a45e480931612017c214888b17921e9458480931f460bbc1758669050a085408b805309423312334cbc90852222c0498a9917fa128424f86691a6e476469e4669807a027c3c690db0f0e05e43348d8b216a00248ec91df19c92c260498a9908a22cdc01e8179013a1e3486d86691446314a54cc093007a1fc40b2809d0f1a436c3c5877902fe061c14482ed05d6103c1e78709013619fc98c8abf00b22a64228805f022e33f416f823114364dda54ccc33239e314a3d2c42911162f2404985a11652059480184510f4a061c55f9161185d1e9604985a102ca400c22885c31532288c3d24a9982ca400c2288b37007a02743c587ff084a1364224832d0662288c89b8c3503ae3b9c617817b027a373458480851e620a7c9098a9918552ca62d0842911162f24049803d0fe22df41358285013e2ca43c584510ffe2cdc21284d914460bac61a81d71dce49fc6174b7d91162f243f885a10852024c34e86950b862ca42288b3714461e9438f8b7c966f288c61c4b298852222c5e48093007a108c402879117fa027a584c7a5187d1fc617682eb0fe1024e17682eb16122cdc04987f1881e0a241e64093a6b62ca43f88c5d18b22cdc6308be126e611242288c570126309a5f0c1d70b420bb46308e9106d2434c5868aef0c720e7c59d4b3782ca4d6c59487f118ba010c62c8b37081e061c55f8c57184e11440ec4b3785da31847488369161a18e459d871318ed1fc68b18185031246c400787f123c6128c62647f18fe2127c69b8cbd26e6337a594cb2902fa458a594c00918dd2c269ad832f065a0c8c1988d8905160a2462e8c6116122ca462d40098a8a0022584ccd726b60a2c62e828918c219fc17682eb06d22c8c59b81ef16120b041668be096530bb41788b2902f6056c0cc8c4a96531a5435182eb18ae13c4594400985da0bc40044cd78516128463a4be18c2e318434e869517c21c7c31e4be18c2e1a74196863b0cbe1cdc2c78cd717c12ca626f82f71651362634e86950cfe18fc62a916303121c7a62ac49d0946319c62a80711b114d6e1759319850a092c2e1820ea53b118494e52d585d60bc4026935aa53b176c309523985d60bc4026935c9b0b0bbc1758053042534e624c90fa97932f2469c4d4b83124a7269cc4a11a412f264458bc9267534be01b8041185d2f2630b832f065a19c45e44cfd812e0bbc178841725a933862518c8899af162463b4cc186d22efa65fcd2f19e232d49b98cd6989b48e4641488b911631345118d1a98e3288c09f488b8852352c228888b18e2346c02f84a1093e363c8ec8d84993b0bb4175840f05020f32445c2ed1a36492c67e84a3193a1594670888b164e34e41b4817115dd2c9e17682eb050e32fa445c32f065a0c8c1988185031233049b98d38910f05f41214429894610a2441c88711060e044454af196662c9c1c08b3c88532bc42145239991a31ec9b98c7ea27b125489e4429885248e468d4d6188da28ea578c429082a0bbc1788af1012e00b40388d61247312542e0911095e310a464e8af12632320a578c84f18aa105417782f1007609bc04f878d21b62bc4646936f005a29ec91c536f85da026463f8369110d48e624a832f066201dc89ec5c122792bc617682eb247110a617682eb005e014402b842915e2128c62a8c9d190609bc04f878d21b6322491cc289081e0f3c1e6870902fe328c8e78c7e997f103c1e64caf851248e2578c42900a22bc4625c4a318a930de38f936895e310a402b8af10946320a578c42900aa00bc17682f104de027c3c587970946327463d8c8d05ee05cc21584d926e203a464d80c318fe1514004c19d02c5001e0048006885310a4025800f15e230da5dbc49523c92bc655a8c5123c6)) (q (ReplayFast.packedGroup 6 0xa441084d279b123ffa25ed1ef0926129425e80b29a4b11ac9024445888a4a42399c20322d11bf637e8732947f137c92349d78b0a491a464c66d01091da601e81790ed1094e04b90d683fb09040fe80b08483124c46441fd8942127470692c91c0d07660b581d883eb05147348253048207d40d381a105d24bac43241f59cd2051499f81cf147e10240458a4d10c901fe01a807e800b07f400281f4925b075c317892d04cd1a7e02191dc8b3b00ac0f0869f0d3216744eb4d17a1b61f3261fc4391c4530a60c591b296ff0ccc192825a94ff124c25e43f78f662112042ca7f20520fdc7ac92d3010929fe04284a3187e3bf22ecc501027a163c065846112262ddc789853d09da176437686a522ee150c9bc4085810a40a46148b7f14fe40825bfc0851a4d29fe5bf91b7205d02165bf902f1a2e405c74583f71eb234946a39021237e116c701813d010a136453f848a9a8f129c81a8d298cee0f52692cb7f205e0fdc7ac816f264e3e7268bcd1720423494693c49d205134961fb84c71eb1345e1fb8f5916fe40148174b7f96fe1294810845b0b2612b477e8aa9098a484432a8d169a4711cc85e4c3f87ee3d640c292d31a7204fc5589016942f05ec0e44967839e02e405e801b001e08a40368c3f1ad10fde1fb901712ce123c50b913092cf285c691902887a7163c2a283d28a8f151c4b34d23893a128c24f90211dfa4a2c8174cdf891e119c94b45a380a2132c24b85a2942f0fdc2369016906316a4859445f8bb205521fbc45f205e2dfc22f902f142e0fdc74584932192345a3c2c5931f09117e692845f2052124c94b8d2319be20c222fc78508a2117c70147859c121fec69385811a521e147014d29906205140b2816b039206747ce4d279c12200486d93491f3a1594614c4a31df929fe226902125164cb477e84af206920c66928831185240a422f8a7e9853124c94b4a7f9a4a01142c7814519ae30a47ce819d14fd20c669284490b1e05144184d259d16351c1fb4b7f893e40a250bcb7f1a4a05ac7ce8565142d349622484df008248ac2c184732051348e7018b7f089238243fd87858f0a01040b2816b02ee3e74707819d0a8a15940ae90411dfa03047ea805d23151e1670488050f0a20043cc84df20a6047c2c78831985220c47ce4c299c12200486d87990ff642d426f8041018630a44c1855b01d2063c1c581c90312383a5bfc4491f463a2a1fbc09b07ee348c70143f781362dfc1fb902908be3e8a1fbc3f7252d117e225845e9a473a2c7d1844d08a2408481485931f0a0f541fb8677205e345e255903496ff40bc74584df26e240a415e896b142f12b477e4945930648bc9a4477b88fa168a385c091011a01a485445a78a0615fa2d1c415239234b2265c47f1cc1117e8df902087ef05d423e848f0b22124480b84df08be3e740ce83f72302380c0d7844d11ca408222fc48f202e124481985911a4e348c13b80c309be05d401c847d152a285c5bf85b30f0e1e2c3c685a70b52168c0c7879721b615e407280e90ab613cc1c583430e16132c3bd43f7a0723bf42c88d251a5206742a2857b08be4a5c24890332302285c2d48fd51a2e251400d8a2b07ee058a22fc45f095240822a4c2b3017d151e2a485470b8946ce24c8293262d460613b9032a2db15e42be854318b545a61aa92f69d0f0bac1aa833c9ce3080c8c64e6f9d0e39ba3c0cf050f0209c4738510998a639f21f0c23f07c1171e33b916c861b171c18650df85024a22645cc8719152c9e0c48b26a13b124c9955055819246ca17ec6bb05f9088e5f3822285cf0a141734d75812635d20f4c03f03d1079601f81e483f3061c0fc4931808624c2829c0332371401e37e848c9e0b3c140588473200d41160a292c3012217c42625007a00e3c140588593262540ee25680b2a00b115409e84eb01093f6e02a813d09d6173268cc13d1a313c16251849f208e3c148db80b29f4b127c0594f61809a173279ac56301653cc62c887d09e07024466b8d35040603e205dc0bb24320c622dbc14508f216da493c471124d3a4e2248e689d23108c41185589cc3187c6964e51830a2c126decab500da0abc33c8e3b1b7902ce05980b1200a39442518f029ca302cc0588e51016602c455a8071093a4112728c4a120a9382e0be8ab09b1716245af4d799172003c89e4c1588d60ad24f3c5db22f2209632d846b12e512de23990c8844b143493c40b58e1e383a059d005096e3a4c969929b1ec23f6c0598f03044a40ec558884f02ca05f48298fa51c1e1c3c05a8c150ab502d6412881d0ede42d488a80b521c108960598f03096e3a4c9698f6125363f6c01f84df13ce414c340828b22c605940be8fa5247a030c705805d03ae1d9c3b288210ff64d8411249e7896e3a4c9698f6109be4a6c7ed91c7100621ec2d4827119ca18ba059c4b71d264a6c7ed92d31ec215945118fa51c16030c0eb89e72076137c686904510c2063c61480b3089216a482c905293cf12dc749849313cd12de6bc8f61098e40ec12f84b720a5131e02a84c69b13123c4f34d799af240ec2c98467262535e612f90530d02164c2628d4788923e8a2e9c4690ba534de22e85d299cb1c3c38a8e0e99bf059494341d98082076266bc0132139331e26f8175248a2a52311cb19163a188c58a4cc58272061c0e34c8f82ea437c54a4c8d82f2) (q (ReplayFast.packedGroup 6 0x232468980930c42188c0f1809b053123260f186230c56124c24882988c47188c31080931a261244315c28d228d188e584862321da317a311cd1b1552344c13e803b013e1e3c43d862b0c46232488546238b420a3438486228c5723243154b099a36078c35086950b9e34242d4827116292aa614683d485df1c3c04242c5837a02e2146c2ef1552346c162826b1612339c13b827518be0c44027828d0bfa425a584c2ef1552346c13882c495530bbc310867d17cd237613b8aa885df1a0c33f82ee911709dc62e480d99ea09f463542ef8cf235d417782c504d6222c40688dd04f62b862508d0091bb128469e488b9aea0bbc162827119e920a6414827d04fe33aa414cc5d04f63182406c40f15c10bbe162826b05de0bac46e86790cfe492c3c4824b1aea0834107802f0b422034613825f18752036414880d111631d46318c7718c21144211871121e1222e12f888a955309d4630488b84ee318a414c27718d50b16644868319120b1433f8d74858b2c242508c89165e1a0c5548cf510521884445866518ce02c42078ae1058a3102633ca23188a00d46338d3b18d5319e5118c45006a4d0c2b291cb00b6336c8ce8cb895c31a7434a82ed05d62b82414caa919121a0c5118b0918ce34ac6a78a2319da112c4144ced944612846228d8119ea33b49c04d2b9aae34fc67891371d85319e5548c89165e1a0c3108a230d3a1a5417682eb24220a7c16582c515c2188434e869505da0bac38e8bc1016230e46758d2b08a24362554cc8916122cbc34182eb24961e241258d6518ce4844162820f0bca17ec5544c679a9e097c6334d65894e2c226a7c4a11a852fb6233842e965f32243418b2f192e12bc5844b2f89422c26644888b165e314412b8b08965f222c7ce8d7b012632245978c7504be23fc6a7878f0ede12746b28b3b0946328259dccfd2422015c14f91151a012cbe4458c891f3a35ec5938d3d0126188434e869505da0bac6c8871d0e222c745978b3b05a20e049a94b0991163e746bd80930c4232243328b091f8e34047498c7517da2c9c6b28d3d0e2a24cc6a7844b09753a4e74984269f8f10a49948c749f3b1a0c6444d21856e306a687c47316a132264458c891a420cbc7d384a71a1d218e0188863013d363624992d0885b144c2164c8991163224690428d809e0a346c64c89895e3222431c86325993e3e31b873b1481111627884449f0b22d47a5c74711592f9e0498d129613288c6388be71a1123160c48ab09117199433c86710cee23145848f4b19c219c433b8679027e3d6498d888a9eb32ac4876930f1eb13d2e33c86771a252c267a58d7526364cec6358d810f063112462c5b70cee19e458480451e96019448d88c525ae06cc1214f5983120a5a7a5cc890946344a6a9cb2f07022cea584c6710cee19e43328b091a260a64670809700ca21f44604cb18b120212584d1ad1aea012c023802f1e96344c658813f09462c22658cd5325be32c27a5cc6b18ce317463185a90896289a2bac57507fa046439b869b0a153c0e45c800f08ae3dac23f861f085a10bc26685c49ddf0f94084914e9cfb15c44b946a984ee39fa212c03d0d521092730c419082a13c272fc707127d39761a786e69c973fdc1378eac980f1bfc8674c059cc605ac729423d809208f25c8cb91180a154c2a78c0a980b301c2a88c049c070114052490d807224326fac13f202508f611e8ac89ad306444684a438676290a693c16f02d63972322c47b090a19123dbc7b71ff524360ba91e122be03aa1b6c3e306d9227e486889f005923ee47d88fd00592d6e03280be960f02c4702844f206d2c0e188817902e2397a580c47d0af5158e5818563160e158458049d393a602ca2b1c5630ace2d6a683c0b90569166e2cd84610bc52f2e13991069593077410844cf899e05d45e544cf9592133a682c6db0dbe18425abd09b0c292196432917c96072d945ab8569160531362e18614972f1c3c7824b938e2627747824b9197222e5c2a68b92973709d47464ac9959205dc0b88e4a959305cc5e549678aa61544534406f80de02e225ec34f0d95111638a817709be2e6a188c44501620c446934445888a3e92188c311088a39840594311888a02cc1888df5097a1134800859325b619dc68244bd888a02cc2c98e0f0b0a11cc5a44445897a02c422284bd1c0602c2222c1a515923ffc22292d31cfa31342c883111bea00dc9938f8f1a0e05bc09e896709b2383c210880121b6156c387877d1e092b2622284bd098e02c225ec4a3208e46dc77744459e9611140588ac91e96111405891b7208d11166938c4d088a400425e8fa31cf931361888df5089a11148004311862240e477791bf1ad12b262518eee9267051456443118622248e0a291c28623094423c8f030622012c49143119e060c447a58c4d016202cc7ff89331cfa160c51f4c4d9e0611d41888f4b1b123ffc4998e7d1f8e4144782910918993c0e0328eef00d635a22d1c0950b4524ce4998eef20723c0a499cfdf0926118c82689329e0702cc23184a52001283e0488cd7141e3c0a231c14500d6118c924470b88f21c2a77ec03b11c13a2e30f848c863f0c7c07f470b93f21c2a734c70f126d398624f80b09c073bbc25680b3088a35a625490009a0b12ac804444588b64a5c2c9850108b643dc6838d0508fa15e40d384449a8f) (ReplayFast.packedGroup 6 0x269e33e845d240125f633a920690ef038443b47d98fb203ea494c35306b6084a485c8730c852376439828f0c89222e14789b290e71c5c38c893e8edb1c3c3b64849a1a200123f4c6c906251e6606184df1c121fec40090b50f32436c91b47738c86190438485a11d21064e10f86511055021e1f187730326021c3f44241848202c4675849f01661ee42518ee0908f15140ae41f588de163c0fa45718cf2095c51783ce88cb01ac232808e89a313442b8854a90531bcc1b6481186b6088412d480d8b9211b443947f1988625f4566446788ce28ea2f0c0750bc2110a25dc71509751e2613a89a68ed316846f34723891e2fb237ec03d02de48aa351c71521e91a8638b86a4819b033442442fb86961ab466c915705f51a761fc90c482230fe4088469586b21b0c428918c8cd3132406f84e08b63150c2bb45a58792459a26ec6c325c9130e36183590629046e08d926689730ef4209444583e21adc17e85b110221f52094c10b025110a608584c901be13dc8ac8128884f1bf42ca8642880309b47d443d589b2300a1e7c3cf00d2019c99b43cf8116023412290a886d7128c2508e4685c3027402c8aa90cd2350a0d7c70921e90436226805e80b30f3c049862307aa2aa46ba8401084e31ac02c80b105d64c6467a826f03ae308c01b82e102f2028c3c787870f161dbc40387ff080a06bc6ab844d00c21da485187650b4a129c6bd8bf30ba210ec252810d04ce0dac26e41afa2b646dc6bd84ab1add01661e78aa91aea188c3f883cf01262aa46ba862305d64c6467a842718d609bc20083d50852027465c805919fa355c22681ae884f0f3c0498aa91aea188c175931919ea126414591b10156013465c817d19b6109c59380b0884f0bb4175826d05ee3302200c3cf01262aa46ba862307aa109c635828b15520f3c049862307aa35d4213840118d5109e64b82eb263233d40eb805f04de12bc22688ff225235ec8ae8d5688030f5455483cf0126325c02e86231aea0bac98c8cf503ae00dc24c91b10156013465c817d19b6030c3b387ad164e4ad405843d5879e024c214828d07aa31121e7caa9079e10040588623164e109a200c3cf0c420274350869d0d2a1a8c17682eb06fe100425c85cf19ea16a491c8cb905ee2f8c1b4844519b512e69258622891309d42614401884e0f3e25084010c46097c2448c5d0852309c01b8451079e23741258c610c42027434e86950d461c8c38a890b0b42361462b84f109be2d521e7c2ed05d60a0464e840f02ca061c1e78c570e12211a244c62304be10a46138451006e16a41389153144d1006311809d24722c9c9258429080230d46758cab08a2122466481690e2a211a244ccab19d6188434e86950d4611160be872308891006311924b164e122421492391a5e0a342d481d7080230e42288a2721b2357c336829f0462306416e44018b52188c9258b270912027435086950c42173c91c8429051a130c2248451226e30bc62884b917862564200817d001e11fc05344c383ae16a43e7869f21a6200c1c592b889730bb41759350891309c413a8cea8853288c3114427813a188c6a1825f18d502763118a23013a0a3458a41e58b22130a04ec623013a0794049862b01361e24213827d1115109e3118789013a07942138489085233c2244c78900e22ad45704429894a33e425091d91a01109e311862b013a07943c48b090126027c3c7876f093a109c0388ab509422cea213c09314661e3c3b79115053e306c24f8d5c83cb1e2467a862b188a00c40f28cdb02de09bc051878f0ede3edc14f92111836355c2528d6e85e342d492041e585da06ac0cc8d6f153a12ac6bd409d8c46079404e8c97001212b46b7409d801218ac214842716120bc4049809d0f1e21ec17682eb0912203420783d10e1243d425c910a901b024c310828d0d3a1a543918ce5174a12e487a448981261884004809b0d3a1a54175817b02fe20a43918ce5071a33e40598cbd05ee0a745e3438d8b0643d2178c2ed05e205940b0838d094630aa1c6c47d089e0e340ba8c4918f612b465e438d891205d402a8cb483cb188c31581e5071a05bc0b282eb05e205d4653805526d50e36311838d01261c3c2518ca2871b18ac2148b09013a1e3486d878f10f6109c1c6862b199612e4315910b01250e362518c7e83cb0a3434e8695188a325c66d81e5092a12bc6bd91e50c2e0a2461b41e58c5600c41c6878f0fc205bc3c4809b0d3a1a546ba880d03ca02c43918715255635d4058809b101a0bb4175829d178107963158031071a1e3486d816f05da0bac178840f03ca32e402a818707a20404384892883cb18ac3c48d7502de00c41c68787095a35bc3c690db0f161e5c3bc8cf500ba030c0f2811f165e156c26c8b770952355a597c70f1b0107960f2807e961300c401d8c349193075c13793888c5723243158c6b08ce23243158c6b051a4c52315c4970c562c2258ac59308ce1312584c49700a21a7434a82ed05d6213c593924b21f6029c6ba80b10e4633d465c817d0e2a0bdc66d836917c9232624e8c5511922c2424f84a30942326c9968ca09613128c64848c980a2125c053817d21f6492c5938cfd197d092612489328c472aa4689933b1552344c6708aa91a26024c310862319ce04fc67e80571a11188e4648d13012618843118c5f1eb2342409f8ce08c47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfec4b74c57864e43ba62ac97b0e8225fa628c6dd18931bd449f4c4181be3d0a59bcb371cfd30ee45888ad0ea6223261cca5b14be1cec53148ef91de26d2613cc2712f530de2998088986b18041064be597ca2b1a613c95d0ea625da5f2cac50ea628d2485ca2114b61d4c52f440186c2121423d8cb70cfe10045f282e112152f96242847b0512190c20a86db0dba33bc5f28c2717b22b5c56787471471309e144847b082a005c1e180ad04de3192200c67f06c2121424184152276100436d86dd1a8a49546a8866b15ae2b3c39487450e8e35245518a39037a235a200c4152276005c2008c2723623a62613c4150802105c1b08c270516127474b4c2f86c2459c8c68c2b8dea2f62613c2e10cfe121423d8cb70832190432189070df6309c61589a114220e0c1c38a39185a27ba615c48508f619fc32184190c82241c37a8cb7082a005c3358c2b057a179c61180a904da39ca615c48508f619fc3218641196e105420b8e9d1fd2418c91e826d1c32308c22785ff1319309e20a801723623a32200d13b080202c420a8417093a40da200c4152276121423d8cb708023f8c242847b196e105420b849d1fc1308e242847b083219045f286f5120d300e5e38ad3159e1d4c51c4bc197822a9c555874f154510061b084010e2622c25e0cbc115a61d6c56d4bc18eaa1d445674b2f949e297c3aa8a56880b298c52f873d14ad100613c803b227611ec2428bc101461e3c3b7867f196e10141b38400880b09e401d84151782028c3c690db0f1e1f843b7870901360b841b08405165e23dc1b48fab126e16247d6858f12112cbe3848361082a005c014818d1806308c61383a306d23eac59784d9027a03fa613c3610702261c508874b0eba28748a68a1498471c241b08985074e27bc3a5875d13f645344f94c038e120d8417985a5185a46341d38bf38dea2fb65ec8ad70e8e2b3a202c279090600a48b88163164e06d40cd909b080a0b725f3c9e50e9a27ea5f2c9ad13421d0c4d24bd997b21d2c3ae8ade97c72f8c3a5875715c52f8e56b874115a52f66522874314792f2603e88e6978f2f1c520874f14792f1e3ae875715b52f16456874f11612f0e66a85589783120c20a802902ca05e48b8816f1f3d2efe36784f0977b0da40a74bbb914a192c45a4bb98aa628925dac6cf062d23a6474898b070e2762474c3830702261219dc6df066e0cec36e88e8976311ec00b80a9077e029a5d6c02b002e170c6a34bab84363bbc3e082349753002c0f949ed8b8623721b0c417082a0d848328ba9093a41b2485c48508f60a24485498f894639221b0c361175a11ec4f690fb002e029c0be898f010a4adc70784a3175527b61b08bad131e021402f841713d9263e0428ba9003e105c4c747f1a3e24ce21b0c0851752007c20b83611d5e1fc402f898fa3c62ad43fc47f19446311a1b0c085175211ec00b809b21f6029c95b81db23623dfc1b08e0f1ff242444c78fc10b521fc25d7c14508f249225d6cba9082a105c5d68c4720ca113c70d4bad802e007c84f4bab9d923b745d2c16917492ea689d8084974f43742ad4ba580821e625bec0970a863a2a5bbc271221d2dd60ff820700592dce733816b1cad2cee0ce921c965f16245da4b27832e431a58bcf7f0b0a3de2079c17501e52b9e0ba90f48f4f137c3d38acc94b343542ad4a2ba4622b32507c58521e927b672484a91d4d1f6607f87d9231918c66128a6109b21684318855a86c305f4757411186c204424e6c6f513d9240e1de83530596410a477c9cd0ea627223d0c6ad0dcd138608483dd229d04a626481290f42138235ac34301b61ad41cf88ee858f0b1c408431d82160c72469c3c70e65217e0238a0e8fbf1b64190881b09f11ea679f81751cd91e8e2c285831f81021e0a580868d4f463c05f44cd8f46049a23ac0e101ba230a1f4c6b903de2df21f3c3530772104a1f2c65b0456197a1d6c3db04360d1c8bf42bd8c2e19c432d41f78a7e14dc37492208257010c0fb408b88ea05142c98b090122131414684cd039e43a416982bd164e28ac0459249009219f433b8e6f02550af62c98475208904ae2c98475098a051404884cd039e0b4c58490e9051a2c9c51592490116012414c90ab12060af42f883ad02561dd428189f8875b11d40a28593098a13340e7809121d2234a095c1450122073c0e4828d26fa2c2403c83ad07760f0c3ba87390e0e17f430289f90b3e2f6408284ff0d4a1a9c1f38b1707ca04ac5dc8bbf178a2dd410f835117910f961f483e5177904ae57382e3068604ac3cf87a9229e217c10f86e717750f9e5d38bab175a2ec45d78b7317520f9c0c982e5043e0d0c3ef44cd8b2611d4262814501221dd42c98475028a2c2404884c5051a1334349811913f204640d3850b0be24b0a266c1190b2611d4262828d028a02445848d890c0a14fc2668a590a1613c40d38047079d296652c84f0964f164c48184c5066a073c1f88775164e1334302853e964f15ec2854b098dc24baa481c47d097d045e0ba81651b82045c6ee81791bae240c6ea41118442044208bc1791bae2c2408b82891ba9045e5848b271baa045c2508de0964f128c6d54b099bbe2c243368de2961305e46eb8dd502ea37046ef825f1bb2494c6e982771bc61c3c77e4ae19246067c8054aa98ce2481a54ec6e10dbe10fa513c25f1e09) (ReplayFast.packedGroup 6 0x105c5278a09036f0e04583412d880218841b08415036e13e418d812d0db61af4222825b0a461444293920318ee21cc49f88870dea2f9c23b825d12d111de20a85f50a323ffa12dc4451242096c4b186050c1217d453a8a4914e21d8421c8a690a2e299a222c6bd0db600ac1758873127e463437a85c3088a1a544bf86370e9625d2222ce7118fd096e36d86ed0d7a105422286050c1217d463f930d04b6342449f86f5057a3ffc20a92a1201e4054335936484b70884310841510e60a3c63b847704b514661c089211402283421c8a04888b105400b802912ae09744b48531117603fc06f8f4c84bb1d843a68975241e25fa096c31b09f206dc3108361090a11ec20d84170c96097490790a107f61904306860b240a234c2af812d06961d7c3ae8aa3217615b44a18a8d021e1b2c2908a74825b157c55d8acf158a27cc3b085970d722a9c2d690bb0ada20bc4a38a91221a14840968a7884bb192c18d84f9036e0974200862106c2106c20a841717b2193414686710cfa18dc53786ab12ee2aec4d28ac515be181c2cb874d14b62a9c3998873124210e454885190a1a238c53c844513e6459c8b486fb04a2322450a4733882a105c3708d4108722a42355c34b0e8e2b0456586ab0b2e49dc2d6464d890a11ec3208651159d192e18d84f904ba0d843198bed09f206dc310841508321b741fd86f5240a1934483431b89f206dc12e840106c2121423d8415083225743258c7f06361b7490786f50c823424483431b947a18845ec8a4514721d1431986070be228b45188a21146a1aac2cb85ad105e1f8c89288550d561b9c18d83510baa231c21c85191451192e12e895d09f20d8420a84170c6e28e43998bd9148a18242fa874914420af451a8a2d0c96145c831843914511cce12e84f912ba234c4ec863914621ae40db86210836105420b86dd21420fec37a8a35240a165c2d687e310aa31cc51e86bd127e19363be8c7689f306dc12e862106c223a4650864d180619c42fe86070be2242c5f28953147a204c5188a410e664bcc35885970ea224bc2af85ad145a20bc2b6910d145210e408784f892a70d8412e88e90c9a2f1c65089530ca2259656f874115b5254e20081b711d20d8412e864d180619c462e4921882a105c80648e9836e097431083610836105c4ae897b184e31543ab8759214225d44b489710ce2180c2fc8bcd25e6257c4b689210abe15b4358859712ca16b421c810f105e443427c41b784ba10041b08415003e06dc4ae895312de25ec62a87570eb225d44b48671179a23a24b7c361080209740db895d12de1b6c20a86bd136225d43a5897f1a1231224d8c361080209740db895d12de1b6c20a802b051a18dc3198873129e1a547ff839312ad25be4a9895d082a007c61389770ebe1d1c3ae896912fe25d485d867111d302fc17648878df63292409ca3d17b229147c78a388ca31d4c3a38ae30c6e2b5a0dbc25d06c206dc32889b510261934477481386c2204c4e886dd090a21cc196828d14ee271432e875d0bea2722409c74b0e8e271430289c88ca306dc12e840106c2105440988870ca21b6c63a48878802105436e8c748ca310545ec88871472291414686710be221cc51a86511aa1221e20a8bd9110e1d1c64e8ace910f105464e8ad6902709742008361082a007c651864d05da02fc399881115b61d7c3a38aab179a2b8a408c36118c61d4c3a08bcd15bd1cce1b08a41147a1cec3a88a45179a28b20dbc25d08020d8420a81b7194619344778c5f05d91936242847b0c0a180431e42eda02a0a9477841b786c2100412e82ed102211ec0db8813220a221c5bf41b785da0d84200825d102211ec00b864d015245a42008361082a18dc399888d1f9206dc3b09364836f11ec20a8017014e43ec0db8c651e991cce20a8ffe8c9b45a420a87330c6e3ffc014848302c6121420a888d11d23e442fa83690cba28344d88a110c9a4052474c4151f220da450a875d14211cce20a87331ffe23a44ff839313a91cce20a87329023105414a8b3718fe32844c589a522d21d1c4d68a8f0e67261c4748ffe85db097439985c306c2121423d8811151e0bb41b0802b002e204c37d8337127e459c35e82150c6e31ea399c25d08020d844b785c3090a11ec65386410e6632d265ccef1202a3e441528369136132d620a888d11122214655c3811ffd329e1288415082e19f431b8607111a21f4444889119130e0c583496f8b86121423d88118c7a181461d425d88020d84242848308f6105420c841710f20d6c12e8ca11022104c19b832d07e20fac38389070c7a19f43038605187225bc1288203160e22c4444838b110925be23d801f052a2dfc12181bf24912046644887904ba32841478401082a105c684900d1022328c253901490230d6c1f68221056a20447af896e9947121423d86710cba17ac31e4c8988023222650c48508f6190c2fe864484bb21e41ad840104ba32442094c9d851a326e68588729923105463a8c89882a342a63fc48508f61814300864084bb100420d8415082e0ccc1f683f107d609748e885e311522eec80a4c7b915222b43a188b498cb0bdc4f2425d882a19c431b85f104ba26744d68c6513010976440825d111131de0498d4298eb34244394c678b1e4812632c6512029318e3a98759154d31864718753118d317e00f90e498bb)) (q (ReplayFast.packedGroup 6 0x3f9c0f889a0852f21c405f872507920f2c01580170d7a11dc10a871b0dea10544d689fb07562b04312829688ef106c20a85cf0c021f0a1d5c6e306c21d8c434881f0ab10b3635e80bf0e3600ac39283cb0dea0d8420a80170ec21d344d68ad720e61814323818921590a7635e913282971c3c8394135826a19340e183ab017e0d8420a87251726246209ac3ab0c9a06f40e180290906057409a83f108f6005c05381c5082a052c209835301f203ca0a5c64d038600a424181bd02ba0eac09a837908f6005c05381c5017e10542b6847710fa2224440887510da0b3414e82e5029621e40f18cd3069a2eaa2b6c64d03860eac23d8017014e02fc20a82c30ad904d61d580bf0e4a19340e18029090606f40ae847b002e029c0e283ab026a02fc1b0841517262b4c48c8ae3099e1d0c07d852315b51936328864d075604d405f8361082a1c945c98ad315561d245714651826a0eac05f83610e4a2f02326c3ab017e27341b08415172622c21d5c135017e0d842418029081e19341dc83bf07560f040b085ad17621942341caab0a9e29f233ec6c11cc1194620a80f322562462326c445081e02fc43e84150d52404a325c52301f516fe20a80f28b5b0d8400b802901f204040e2852b178112fe85685ac889f1214200c3ed22e90a5e0f88fe6826b02fc23d8017052e0d7c30185ed026a0b442008bb1014e1f4c82181c3259e12fc3424401826a02fc14b82d1053600ac2fc80170c0a445a09ac2970c0a17e430186db051a02fc20a802b002e191c222844f0d2a16fc3418409026a11dc4a7898d080a10022dfc0bf052e181422784450056005c32385ed06be10542df87d32086317c4c092cf05d9113e222844e822f05bc08b4297817e0a5c222864b089f103c43e8415089d192e14b8445017e10542b6444588f6005c0544297817e192c39282d10c9602fc23d80170c9a0a5c0e180a705350a5e168836108f600ac00b844507e2104c25f85fb12520a5a326c64b017e0d8420a9073082e22c438891ef206d192e05f841520e60d841e0870f116118e62b788348c6b005c01480f90a4a04022dfcc4b1cfd16b674d826f1fcd15b643e8477a07a09dc5cd444f8d5241ca079c0f318091116222844f155e1cec555444f8e8a1d44571444595b62b7c39f8aa6858b007c1624401882a105c7f08fe3089e37a212ec6c709e106de20d84170caa29ba05fc4150802121412e847b017e1112096c4a31de102fe12e84150802342c68481b7025a08c41b0802b002e007c38488731ffe02fc518847704d618dc51c856d1f92084c5d682f322ce39fc37a817910260e9c26e87e126821e3c5f08df68adb078c0f78c2f13b111de5188231082a00ac00b8211131607b47e440bf84ba04b41188401082a00ac00b80bf0c6e08447e48c2d080b3f740f581ed13d102fe20a84011a12342c439825d025a08c4202841307e20fac05f4405882a105c806835f0c2a11cc24e900e817f10547ff84850906007c014841320860fbc32f80bf02c632e212ec4150802342c684812d04620d842e18fc9080a21cc31986391ffe09b461185ff04ba2632202c477080913e651684390a2e28a223bc401025a08c412e4405882a10042e18fc90b7e06dc09683610836106423b856d14be10142fc86351872263488f81eb1402276c1c78353062a09bc7ff8c291cfd10161b081b70802105423b856d083216fc242848308f6106c0158017003e00a43218a57080a2cbc88f84f90fa6148c2988293077e03ec73f88fb02c203ca2b6c415080210642df8361090a120c23d841b002e00a42ff85fb0c8613e45678ad30e762b5c1f8911f07ce28444f7838b1ffe0a4c1df8e7f122205840ba8f911e9a052c07c81b9128513e65e2836088ef288427c85ff180506de096823108020d841ff81b708ee097427c851918061d5c2ff8a5e84bb1054224825d2542403a12ec415082e4034227825c8a3313e460185ff14ad13e62fd85f91215097612e8df688ef105420081b7090a11ec222c63d0ce2405420a8417094e40321ebcbc914bd0e0e18d8ae30e9a2aaa18dc7590e822aba12dcc6315b61d7c55541b788020d8420a81b704b60bac364831b1a1624fc37a86fb07ae3ffc1c18a150e8e28721ebc3ff17b20f5c4d28637159d0f5e3a3865113590c6e17584151935096e2008c910802105412d8ffe84bb005c00f912084b704b4118825d036e1c242008361082a3f2412d8f4d05ee27cc3af87470eba27944fd83d713dd096e20a8017005204f407c80ff02ca061426c8e7f174e42da0dbc36108021b6c35e8709025a08c420a802b003e1bb40db82eb05e621cc8c684dd0b864d044288bad04d63ffc6fb8e7f02f200c4051878f0f1a1f8486d83a5126e0da480893271f2106de35e86db025a08c4200862106c2105400b8029036e097412d852d0a6611cc07f8c7710e624fc7ff86f517ce3d3417b8fc884b704b4118825d036e100436d8921082a005c00f802904b614c407f808f063631d47ff431b882a4a848078df71e9a3f2422782f713b5097601580170b86084a12dc6bd0db610043108361082a480c63b8873127e221c37a8be704b632ac504425b882a1d346558a1c836f1af436d812d046218841b08415002e007c20b85230a56149c901808f18ee21cc49f88870dea2f9c12d874d143a06dc531425b882a) (ReplayFast.packedGroup 6 0x17fc30285ed0c061894313808f01e603ec28882cd11ce2a4c52f897b03d62b1a313c0f102ca11ec00b80a68c4b03c41bc80bf06c214ac28f82cd0d0517fe2ff8ad30ec22aaa2ffc7570eb22a8a166c759059a2a145278439153d16fe10d92e88adb130c3ed84dc89f30de4078816508f6005c01485310a4603ec26184dd0fb616fa23bc6c918a110de2a9889486f30d84092813518750bee20d841906f20c2c88f425d890600a40b0863902b907b64b287530e8e2b8a092c1ed024a09740788165017e11ec00b82fb25e202b217dc02901e2059424180bf040605842df425d817e03c40b2813506c211ec20a80170e4a0f1c183820d015a12fc3a3898a841b0bac3648c5108f6105400b83c7060e02b425f89ac824b049410641298dba1bd4146893e824b03c40b28017005204043638135017e0d8438d86350dea04a40928a2c841b03c409a80bf082a106410689d9068a1abc392837f18e621548aa887704ba2892106c361082a10643a3825d01e202fc39282fb041a03c40b2848300520ed40b0931f10690ed60b2847b082a005c07980ad050e10540b58f9085f702fc39280f102ca11ec20a801705f602fc20a8f6d0e4a03c40b2848308f6005c014816106de0ed40568e53263e09dc90289ac875710540b2847b002e0bee07980ad050e3d32106ca8101c227ea101c6c90df60ecc38e41ed86c203c409a8a3d03da059405f847b082a005c20c8725041a1b1c2788635078e0c1c0568202841b02fc392836101e204d451e81ed02ca120c23d8415002e00a417d8acf17b244cc85d86c902ba040410680f3076a02b217dc0bf0e4a03c40b2848508f6105400b907305f61bec4aa820d078e02b44d280f30d52497c25f420d82ca005c014810104190bee53c80bf0e4a03c40b284150056005c014871b0d0e1b2455d89f30202038410683b5042a26940f88f42841b10540b2848308f6005c0148161014e03ca0f6c129154e1b7437a81ed051a24fc363854f14f108260158017186a0852101c4bf134907b63b0875f159d04a60948aaf0e8e2a9a094c75f0e9a2b7a092c745148903c64388135017e0d84015801701e20494520872507920f2c094820d042a1b142fe86010e3630ac51c4129826a049452080bf0e4a0f2c326898a824b10541b080bf02520bec1668b93026a080c0928a31075625740f781ed04110eae30285f50c1228e451a8a210eaa13e2104c98b078a2762094c361017e1054384813504120d8405f841502522e4c14bc02b002e17e43028c6e82530d8405f82cd026a28e43aa8a2d0a2e28a42968437144103c643880bf06c210540788b9302520f1417c8297050244aa17cc3610ea622b214bc41506c202fc17d82cd0eb21d5c092829715462adc4f78517151a07bc17c897485f71c3c7f342f98a5a17d452b843915850b3620a84170e1e41820c5c4390a2e2a22094c3610eae02fc0948203059a181409289a1156e062c31383ab13dd0b3605f8125082a0a5c4ba89a1156e189c0f68fe6852f02fc1b084150295080e1b08709026a02fc20a8208825310541b080bf17261d643ab8709026a00ac00b812918de146410182098296300a101c02b002e105400f84170c8e179c4ba8aa3158614c428b88df1e822a340f5c07d1c2104a620a8361017e092c89540f190e204d405f83610056005c07888b10e4a0f241e5812903d6085436285fd17e61c6a0f5c0bf0e4a0f2c1e4837f06c210540f584bf134a26143af8747132e26b485d9133124a1b1c4c882fb038222f20f5c0bf03121c92094c8b110e202fc39283cb00560f241bf80f106c2105400b820d18b204a40158017041a1932094c9a5130a253c1a587470eba1abc20289ad13420be490787d5130223c497e40f190e207ac14b80f102520f148c6412981e20d8420a80170052105c4fb81290c0a17d43048ad3158e297c3b08aab0a62148c28b88e70fb229f454980df08723d9a094c9f7017e049455e86b912f607bc0948361090610542988aab0a3e16147f281b30af104a620a841911ce04a428886c109e22a4c06a810b0a4e0f5c698412991ce105400b802914fa1f6462041258836105416640f186c2106c20a80170832007c07882090c021afc4fb897b0bf217fc5f18ad3223e1d8450c8aab070214c41eb808f1c0a0a046fb40f183c600ac00b8abd01e227dc10986b9024a2aac2918a7d0a62239c17e87d7102a145c3348a92824b0d843b0860515a503c60f18361078a080c26e80f112f6035407b88e7068e29f435b812915561d8456986030bda0f5c563812514ba487a094c8e70a5a145c1eb812915250a5e0f580bf082a00ac00b89a9052e11dc55e82110c0a092c5698625202511de0f183610836106430085e70d7e17e44bd8ac717c62b4c1a3821d0dae447c3b0823514322aac3e082e507b214c428b914f11ce042c549429783d626a443880bf083610540c58297059b1afc2e7418b882a4634261818b097d0a5e0f58abd135221c405f841513ee0e4c0f8864d1fad07ae43880bf06c21054015801708321c9435e83c907960b3423b8215052e1d2c2b68ab713d22a6c4cd86050a6212fc4b688d9031607ac2788f4301be29b22b6c3c9079600ac00b86bd08ee085420a86510ada2612328c74b07920f2c01580170d7a11dc10a83ab1082193620a856d831212fa1d5c41520e6))) (q (q (ReplayFast.packedGroup 6 0x17b43028a5312be03dc4ed80f50a2e292a07ac1ef06820874056841f0d621bc426480f50f8e08d207bc6db090a120c00b80290a621b0c49f87070752070c07d84dc81eb165c36a883b0d1a064c17182e5136e276c50082cb0752410a078c727017e02b41b08a41041a1cf42918a39144a17e42968a31083e288205fc0ad06c20ffc05f87270e8208340f68be30a5a148c2fc8a5f14fa107c55e40bf91620d8420d84170eb202fc17c80f101ea24241c185ff2142316c2fc8a9f0d221c0454d8605141225a41c28347043a180c52782030a56235403e83e913ca0d6407b8313052e0c5207ac0f105f202b429180f5037614b40db82390a2e0fec32b8c5b179a1ce437787010abe14c430281c1026a0f7410d896314e2233c53381eb1405086e20f896d156623645448a0b03d70d1c10e810b08720b943ef41c192be292452888cb149628045298347043a1acc08586d909920b941ec8a12837703d41b08757015a052c0dd40f586c21d5c1ff841b0832180435f85e70a6217e45f18a7512ea237c5618517223e0d1c36b821d151a2844264810b05ca0f64190881b09ee10e428c40f185f20d843ab80ad01ea086c29181eb01e22f8c29685f9047103c61b08757015a121428b8639179a03c437785310a5a07042f385f90cb9070632481c114ae257c5248a511496280432986b309920b943f78a528383052c329825b083e26fc4b68ab311b22a240e08a0a84b726e44b18a71119e299c50181c18dae01f408581c083d714b430281eb14ad08e65318ac1083e2a0210dc3610eb2105c1c185ff137a15d4542860506c217fc4b48347043617b42fc8603153e2a6c5278203087214ac2ea88d510761f1c11c40f585f20d843ac80f50bfe26f449c860512d20d842ff8383083610642f68603153e293c36b82030a561b0446a911f021201f450481c185ca0eb207ac0f505f20d843ab841b08322f8c4e289430a46145c1ed8a75151a1b640e08ab70c021afc4ba8531223e0d1c10d88df14220b941c284e10fe507061b08757015a107c0ddc52d14ad03d605f82f9015a00ac00b801f005214b407a88fd0bf2227c20f8523120104d649e841f126903d6440887505f214b40e0889110da042430285bf10f102fe1b087590ea60ffc00b802902ca0e6c05f80d5059a300c12d81ed04ba03d407c88e301f60bec1a48a1505ca0f6409a894707fa2044286856f241a195c5488be514ca0a7209ac109105213343f340f586c21d64166825b01aa0e6c3a981bb128e04d41ee80f513e60cfc3fa92fa859b0b3429585310a66080c52742cd81aa05941b0841b002e1064014904b01f6148c2938511070617fc46a8775150a447c2f6834912d21b640858a09153e087409382e507b2271a14ec8ef0216087c86140f187fa429a05fc0bf053a0d8412d875301e214344f985251522238c08586b4853b0d843a981358aa629e205fc0bf026a19f41cd83610eae0eac2f686050bf21c3c386855313be29c44b18a6d067e4bec2cb81ef0b5e1f52101c0ad06c217fc53485f9083e2a6a0f5c0ad0c0218140a5cab7083e29d209ac1650cfa1b6c1b08757090a11ec17586c30986137449f8955026a1b6c387855302de29d479d85f911b904d623d81650ada137436d82eb09860d8438789ed1cb102fe05f82f90cfa259c23d81650ada121426e86db05d61b0c49f895502ea130c0568415003e105c298852d0b263d045b9813501ba29242288d9c826b137c46740f1882a10645df40bf86c21d64078867d017e14c44f280e114d103c63a983ff04b627cc06d80e118c2149453c40bf88ea277c06d88ce815b0d8420a80bf03d6080c0a58be320e602b43878ae2815b0de41b081eb0406052c5f185f901e202b43a083df13ee2af419f8395026a239c06d87f5260904d61bc836103d6080c09a85310419052e10181eb026a02fc1b08415148a290439e814b147108361c18a4514821cfc516420386f21af410180ad01e2059409a80bf090a11ec20a87250e36255437d83cd01e60a1c1da8f4c840702b41bc80f102ca005c01483d0815b0de40788165026a02fc1b0848308f6105400b8029053a080c0b08725078e02b4079820d060e12fc166898b0e9a265a166c017005214c4325429d859a0d840f5829d06f22f8c3028c550bda180c20a8017003e105c5718a5f158e1d3455585310a2e023c1eb8e1115250b3605f841506c207ac14e8be320e6121424183790db60bac361893f0e0e03c41cd831b13ba0dc427c429d86f21b6c17586c3127e07ac0788165026a02fc1b0848508f610545228a410e7e1cf45168a3909f241cc4aa871113b907ae1bc80f102ca04d4241841b083200a414e81eb14820b34361911f02c213e42a88a2c87a34bfc08042cd826a0a740f58a4106f203c40b280bf06c2106c20a841917260f4488f86c117710a761bc80bf053907ae1bc80f1017e0d8420a82cd0a5607ac3ab862520e60eae2a98a7483d703c40b2801703d600a41bc82cd0a56040420a89f714fa0e540708f5b0a9e2aac12e83aa859b0b34078816503d6005c01480f9017e0d8420a87570c4a41cc7b689ef01b6237a312c70f06c10b36078816503d6005c01480f9026a105447389f701b60e547ad83d1106a4c7c1d541eb86f203c40b280bf06c2120c20d8415002e106400f8029082e1b0c88f816109f2) (ReplayFast.packedGroup 6 0x1c44a801f010e121423d841508321b1c2788635077a30b465b8724824b1d24454408d800e225200fc01f0119043e2268e26811b021c1e18165000e225409a88a906c21d244d186f51169007e0da81c3010e0f0c0b280070906225409a8875134630c437d86f5110a3e1c44488b50af621f42b383870165001e0928087083600ac00b8419003e00a41b0808d0dba1bd4003810f113606e445481930eb61a9435e88ac8373192404386f50dba106c20c828d0ca61a9445286c50d7a1b2445088ad110a20cc8f48c72821f021c04690bb10ea29cc44c810f07e248142af86f50dba049420d841903261a9435e84bd1159064e02c80ac811b02b41b08125046213642428417116a080c44e819311521d0c4568531011a14b428b886d017e224444c807d0bce196c4528bbb187d064e26c8203113a0494043841b082a0854456834f03261b1431985cf0bf617940f18891114a06e410e885b11e208dc03e824c83271364101889d015a228405f821f110206ec0c985ef114906ee26c8215115a449442981bb049b0714436421f89b2085445681250d5a08c40438903038a221412d886d05fa45ac9144215815a17e429680be840702b41b087450e9222b445485f90c0602fa08cc1190499049626c808710f2049400388b5040622a41b080ad0e8622b43048601017d080e2fe80ad0c0e02fa092c879010e049414685f10c0a0d8445682150406314210ac8b5259e1d1443382c51139049643c84d9010e121410a865b0bea17ac2fb80bf024908562278087090a007c90280ad23c6219c32e85eb0bee02fa101c0870d921b1434782d30be20a340158017000e23b4907864906fe2ec41e183c110e60854737899d130a2604479899b068a087c101883910550976226825c8233157c2b08119113109762258dfa84b721e444281ef114109362b38874846b15a44e9422f974a3e5208cc419082e0464285421ba01e16a4812420d8b524072046c017003e30dc046410b807e042a084c1710211040613f8100841300dc93e42038d7621da0fec3f1097107c636e8c0683db288c0fe41eb807a108a0e0c3cb1f0d06ee1a887a083731ab472e41b7844e166a0b6c2b107c1001e1f88a7680030004003414ba162291a085c2791dcd042687192c6820300e497140f780724b7a07ac16d0499021e04388b081e310144b6895703e2253a05fc8a11122107c44a4087817e223404380f10386148c21b887081e3021c07884830832105c07b8335065a0fc41f783eb01ea101c5578a1d129615ec361850b13f62a5c1c58f3481ef03dc043835f0826005c014810102120efc1f383d1077e021c33e810b0aa215344804109810e03dc22285f90c8a04241dd8187041239bc4cb867d0a9a2642084c08701ee17e432284450056005c30282111cde265c2a888f2820303dc043835f0826042422283610296121423d86431cde082418383bb0201052e4cb87551341042607b808706be104c1df83e70b5a040633e83610202259c48841018eaa259c48440f786c203c407b814b015a01642078409010e0d7c36d81090e6a1ce40db909b0d2e0404242847b0056007c321863d0586179c11741b78906062e0d09306821303dc043848508f60424161865d0bce18f42078100821303dc207810882972b5c3aa8aae8213121423d864302030d843898b9681ef02b402c840f0812021c1af86db01e2120c0158017003e00a42fc82d105960b4c3228211088a1a5408080f7036a04242f68a8f045e058c19e811d0a22270a084c9ad13f60e743c040f7802e00a469a80f7151e26b448e83a10f0103de241802902c203dc0844101810e17e4207802b05a20b4c34a8445002e08443228409037206fc0438483002e00a40ae81c9220614ac07b810102131e0426788f281ef03dc4798391130d03de1d0838f11ed021e05f888d06c222b43a880f10056005c00f802911360d843a8813502ca120c01481bd038a057443a88b510da021c07b8888810f04241f883610e9e22a417286f307220f8c1b680870fce157c3699293241a195c452821f110104d608581c310e1042e0158017003e00a444d40f787e225e2078c36101e222c439d88ac81eb1214241833707d6397a078c72706c203c407a810b0a4604d407b814b13ee02b428b852d0a622a4c52f88e7083e0d0c55e86010bce25ec0c58ac681ef148c17580f682970d8439e80f50216148c09a80ad13de145c2968531151a295c46f814b068618042f389751586062e03e8439085104d653e873d14e9042e085873d0e7e2a8a085cad30e922aaa07ac6030bf203d455e8727015a120c00b801f082e297c20f8a7d036e17b4302852b0a222aac563897b011e0f5c54985770ac210e470f40f58bf20a34078872706c21cfc07a8a9b0a4603dc29885f913d214b4528852314da005c00f8029082e236407f80df0bda1814559808f12da01f40c58dc881eb180c1b0873f0e4e1b542418017003e105c07a8135036e29a4295851111aa181454285770bda25a4047810b153e01f41a68439043a4a8c61e8e1f10761cac3f241b7851a03c4393852301ee14c429189df036e07bc0dd41b78a46145c53385f9036e06ee3028962836f233c0158017003e105c118807d0426023c6f584390bda29c209aca4f0a46292207ac3610e7e0a34078835f0e4e02b426c841f149e)) (q (ReplayFast.packedGroup 6 0xcc26f844d0f3238240588801058a436c88940eb893a4a7c72b80eb082f358474c40eb80c2127494f8c6b18da170c338844d1c121fec0758807082e12947544417833205b42dc858f07b211644a4930709e613ec21d85d10dd5105624e929f18d631b40a144058312458a1f6c54b0b3a135401643eb8e620f2e37a8e7d0ae60f2c08c89a30a710f2e1e592ae85f30be405f43e981320324016419f982a19720c9c2d303261c7a0abc44d1749034e04b806512d6246c02282430562055c81c819f0b3a00b426a80d287af04f41eb43e7807228ca1f1c28f21d504460e6811103a101ee03d86a687c30c1c0c3924e815b09440a28f410a7a267c3da80ad09ba0ee43e2430984a2012423c81451e824934034840d05fe1fc2047c2510ce231342dc85c31a0a012414789eb058a1ed46f891f306121c5c04786a50a3e14ac26b43df8e5e198a12bc46d04ad0f762c18554821f206408743db893e3ac21ecc58f0e5a475a1ebc4eb26490dc60bf837102bd0f462e187b4879b004c938434f8c360d3a1e2c61924290f0e0cc891e8783030c0b480e88023170424a846d085e0054008842b09d2185c0aa831d26d10efe09b81a114990eee236853e876b1d0c5a843ad85c21ee21b3c49f1b45099e0eb872104ce0d9c8b942af8cf20aba12bc67905c2095c02590b10ae10abe157822721cd0e8620383a08757128474443a9894240521d0d19f0d4d0e767af825912450e6e0bc850883e315e429e86e903e10e5623e85410b8a256a1c8d0f9085507de87c81f6871f05f458243898e62197a1c1cf83247a37421bdc49f1f9d0de66fa8ef8807f0bdc01f836904a648648818a991646016c18b91e30d261a442a541ed83da36c21b6c8c51ec90d865d28c1903b10d660be8adc86af0cfc38f43559ebe09644e043519b6636b42448db0869f150c166434b894636ea1a4cf0709123baa1a3c4a31b5d0d162d082f324f50d061478d6c867f150c30f82cc866f27e4098432da4ae228a190c01323a50c761698204843f0a2c10f400385ee000a0aac5d702a9081692a90cf059903fe237804b09d6050440b809119ae081407f431b809611b465484eb24ca050485c911b08fe335c03380690bfa17ac07f925508d63a1a003c00716e90c560038b7c8627001c85742fd800e1a7203dc00700f5046e003811a84a7001c12942fb800e432a17cc0070ad50b960038f0085c7001c46042d3800e1bda166c007091900b6003802c859743e43978706858b0a3c94c42c3853e2f2a14ed2b106ad0a5e2d0823584da08d212ec4df0aad096e0a08f60849b001c48d849904a6055c12142398e0a0dea11bc5830ab108d63df8eec845b349415e42278dbe4cba10fcab5001e19e46de80a908fe495210ec8090c9e202a10ac26d1dd9080e1458bb682530a1498c82e70cfe092c09482af23e9070662681b70c1906ee0bc8a1e837319b43c141938d26152a09ac5030b6104a6338861726320abc32f86f50dca459a087c5c3111503c60bd930881d715942a28ea9252a129474f40e7a02204fc77b40e184ba40642288df8800703ac00180e681bf2ce457b8389165903761f6832706a60d6c93a8d0681b7001c113822d005902fe0038973200e1cda056c3c509b9021e13d8310805717ac32d40298942128c783401f803e112c2288e1e803f043c83a4017802e11342258e28802f38842289076800f001c00f8029002e2254003828d010e1b1c62880db1f0a0d82014c5230429005e26c80ad002e007c0158531005202fa015c017003e00ac28b80dd0052136406d80ad06c2228411c841f0e8e296a06ec01f010e106420b86f5121d00a606d83611e96001c04386c5005100ae00b84d9000e007c10a853a802f036c00f852d0a2a14bc00b83490696238a00bc087002e00ac36288a08057036c003836100561d1c2fd8aba8057001c146808718a217ec56040178d6e036c003808701e2005c07080df116e238c0e086e7117a21548aa8a6a802f03c406a85a1000e021c0158017025227cc47186c901ba24540e083c90fd20c5c1aa82108253036c1b08747026a0d8406d8747025104d6003828d010e230c23b88ea8253021c06e88b510e2221437a85a481e3001c1468087025222b409a80f118a104d61b080db0e8e22d2094c8ad0d6e036c00380870dce215442e9155228229ac982837f072a04a448281c1132504a60038087063a3e1c45e400786c2007c0038087111a22a4094875d115a1af4628832d18cd04a61b08007111a22a43a588b4824b1b6c5eb41198dea329200fc01f06c102361b48f94803f001c046888d003e2272046c0870d7a023444e40f18d92221206dc00711190236003888d010e1d843a688a9005304a445a401f8ebe22b2003c08d01b600a41a98413011a021c014835303fa22d442b80db000e225400f887108f6005c05384830832105c19a83ef20aa47b443a850b046a2262014c087000e2254363801f0051036e0438007112a1b1c00f83bd0053105400b8419005222bc278408d810e02b402c808d0d8e314445a8193024a0b4c16880ad00b2021c04686c718a204d41b08017003e106c015841900521d1445686db0bf214ac28886470d4a16c461680f101f221b408c888510e2036c7a34193826a2272092c193026a0d84092889c832702b402c8087011a1b1c62888b4826b) (q (ReplayFast.packedGroup 6 0xac1708a8f035e11844ac86130dda45da0d7c25505820b1c5c1813396162c341c08b0e802300ac0998011007e37ac24f932d1bdd00460998011035e128c71e41af8266004401f8e74802304cc01f81af1f9604cc01f81af0cea08747718eb71fc200442568fec835f04cc0d7849f1af24cb47f241af826606bc24f932d1f9d0bee661805e835f330c75b413382660d5401581af068d04ce09982fb22b60a7c46443c396be1d3c5b04355a63604ca17dc133035e127c9968e84849b128c6c941af8266185c33a92550c42024c55285db150e11841264073950e01cc0d7429582ee1422126c2ad24a206be8bb909b0dda4a72099c24d043a32c40158355049a08741e181af093e19c401f901b08a23e8c7a7861724aa188404993271f262fec0b786fd0f1a400c26c90db091a04cc14a41af849a0d5410e83dd196200ec01f86710c2e403480d8495035e0bec23a43dd86aa093410e803b007e185c2c18671201a06bc89a81751e9d0f0e01f8df8835f06bc9b44355849a12e410ec6170cea1884049821c802318840498010849b00ac01f8131049a4964158c05f08a21b32126c03f093e1884049824d201a406c3388010849b1884049867509463c2c0088f168307361c1ee414189b2107c8c980fc8263128c720402ba35a00ac01f8a23203100ae01f802b144646b47e5402b8c42024c0a0835512d60ac421b91c1008a093424c8065012e185c33892550262060c668802a86ab46b41e1862101260504511803f090a12fc48f818f14463e4c68885b306aa3d3a25fc03f028218840498c6907390f0e1e18140897b008c2ce44b9807e3a02246c5a10b5512161378e80828300fc0a08499247a011461988bf1966118c5d7805b09073f2c1888f93001a3d3a0a0d1ad02810976566882304b911ee0428081204507a626f8a2a828300fc5119019007e29ec5118e81201a3bcc31080931a2202140a085891f2648943c684ad21b6406c9a481e91e9d054607d893104620c820a0cd110c42024c0a081511e9e137c23b433785ee05cc19b4477a0364dc47a7447582de3e4a227c18d099e21ba222c49f09463c5a21dc2ad08120b6a06ec0dd039d10d62c28c7c883700f45e5441786260cf218ec31d1de11056147868882ab055472143ed974a36a211bd0dd046d0e862258ba4830701940238182866f2ea4074431d9d9a3ae4102cba5062104de26f80430efe028c3c381370f1507a63388617082a446a0a8c47902a104de3cb81e8807f12a401f8137247a0b8410f849d1b6e080c786803f026e46c4017916302ca126487d828b12fa025433a90fd0d8a0b8430b85b5063a1274226861702ae2c5c3b94137807e12741028137095204a47214137807e08144a682e1093a0e840948137011e0cda09bc03f040a19d41d085c3049609a41708261050a4a6498c83bd05ae389438b85b90e321a944a684ff026d023e23c808e826f170c142824b1be21ed455f813715b208ca1d0c4a9040a00fc142894d0cea12742e192992632092c3da92ed02520cdc1a6cf41224e468a119c49d046612b48334233815e0d32102c233007e185c33a820505122edc170849d043a12a40aa434d886a017c256801e840b081411940158c2e19d49b485c108da00540cb819b21362d5c075936c8467127430b803f0cea0b8410e8232866f3c340868db6840b12a424e80b1007e0b8433a8617043a3b940bc90b70f1a436c10281559e1a017c2269358802b170424a842b08da10bc009801502aa1b1c87c86fb26c508ce2548e42843b49548734209827a10ea093c1711ccd00fe01f8d39024e105a099c133027a061c0d2858f01fa072c18083a083070b8c19b4141828211e4064804702a2173427684e50412060c99186a50e6e175c15e420981920504023817b08f234d419283ce805719c430b82cd07da1be437f802b0c7907ae19f890721d5079e3ad8b8e824f106c24e86491bf61114807803f024e3f34137821d089a00c4030926d10c6496c3c5823309b61de43ff820903d6079c3b38107089e4c72093c05301aa1134030849d027a043c05881792446122c80187870f16136426d90b5100e1de42e68a1b04123e541a680c5024e113e3cf9125221a20cc27a44458b82499401f443b851e0f8401389b288734c9c7ca441b893a106c214c4a91de9106e24e8d150c460d5401f4419819205ec69a44158196163c23c8141048a067c2eb85f50a7e14f427685030d4a27e42a1822f834e252201fc4a9007e19c430b849d082a05d48f0878d21b608bc102900e845f127477a8d150c4600fc20a84351f460e740704205a6d21c248fd855a82a30bec2c7819d02a1058e19f8204807f12a401f415789be19c490390eb0e12168451541518ce211f458089490af24c1c39684fb13f2241c307861501d717740a840d382c62c9c0cd89f9124500fe075841b01a6105c01f849d083100fe20a849d1dea126424e8d4b0162055c01f844d045d00fe24e80b1007e37720abcded02ae3e22069c41b01d6127453d8429082e126421c80d31e1910e6022849909be01041218cb302ca02c421b8ee51daa0bdc06180e9228a4ad221bc49901a7034c12944298c2e3b0472b80970932034c166441b893a105c2b28ef48833452c8074417893a3a0a20ac49d1ea103ae338849d253e390c72b84151b4203ac7338b73082e) (ReplayFast.packedGroup 6 0x4d499a861508920aa4158858f160206740ab853303ce153e753805f20c90ac601f84db00224a7c2ac42a9807e136c008824b0b8619c414282d704d21884049802b055247c43da8df10b72098426682b1067904d601f84db00224a7c142867104960b5c15485c3005609a498c82e70c42024c376833d0aae04648b385590b1e04d2299c53302f2153a2acc4451d3e41d483d905d0ab202c22b0c01f188e11446cf8e070ab309cc04045578022170c338824b04d20a140158621007e136c04982d705521bb419e91f10f6a37c42dc84cd056313fc08e81a10561154e74f805f20b90ac601f84db0562154683a84ad1e290ac624f8011253e136c01f905f05623a820cac4a3032a3b4a2a7c1711cc903b61e680ed09b915360bc90f48a974d5432c851487e720d41f986608a772e545c4874b1731024e0498d568a673a3c0b78fa08a5f06946b5452580921ed488e45198b123a7a28ac58f23ad143674790371f463d720efc1df2349142627f811c89f33a8424f8e9e89ef403480d84351e9d13d60bc8e9689e70f3492744e79caa05ac7324477a03211dc74044e1862209cc74044d389a6046e08d850a89b7136c99686710c2e176c11644db8ce2185c00885c305ce176c98d819f047e46aa26ac40103e5134659f8b610eba2d7a266c61724aa18fc38c86a088eb06bc398857e886f10dc23a87570eba2dba23acb430e9e2d1220bc35b08290bfe17f8b5f16d21d7c5a042ff88ea082e3b0875b1685080617f82010416105a261c037008200f46ca41e783ce130a264c4ad1c85079e0f38ba30ebe2e320f3c76103cd130e5cf8b9d0eba2e2a25fc4bf16e605d458b44bf8b12349c3d444b98b0a1624811448d967e2d7c3a58b64890b1d6c3a48b7088f745dc8e2833c88eb2d843bb8b2a87870f0c5b1438b963a2c2c1c58b0c858f0b1c599444f951e07ca151c2a3089e1d743a58b7083030604058444f96d21d1c5b6443796d62da43a98b4086e70264227422984521c041b9840b87ca1a5a1c2c3e5059e197a163cb4f070a2cf2099c2c702650ff60bc8e7e87bb0f7474143f1951e4bbc88143dd88f6403a1cbc3fd017d0e062a191ea86ab13b407e434380a602640648ad510fd0bee37084e685eb03244c48160858f0b1c1c3926e858f2c8c1c98b3085832d2c3a58b5085472d045a18743168d0a4e0d7925526c60dcc114421f8c7a18fc240800684073f04836841b1d5d07ce1f282b50cbd07ae5928d53070a0e5c59141b5824e02c20d7c3fd07f2197a0c0c17902ee395a0abc1b505bd049e0bc8126820f2ca487f8c110e8e2fe2041c675055a45948e8402b8cea0ab48e883f105ad0046041803f0302355c0088499005630a41498f7121d62aa45db81eb20f61684384905d20ea16143d3402b807e06040419019035e020c0588181007e004424c828b040600ac083905d1ee205dc0ab41af8106060401f8d570022087c80c402b8302020c01f8fb10056387478a805d01623fac0068f711a7200420c0c0110bb619c430b846b24aa060404a849922f20a8c0d7807103e50a8e04a849922f21514160418185c201ca041c6210126004401f82c701060a4c0c081eb05e906060088083052618840498499012a45e40f582a281070b1c008803f01063f2c0c082f5893e3fb20f5c4990c2e025416685410ce249540f542c78022352c00882f503020b1c041803f24b1060624c8617012a0b3419f86750516060217ac08305ea00fc8c242f58022126414590fd12fa1b1401f80831f4a43ec18b826d16160bdc24f8f72858f0b1c8a58010858f00fc00880830c42024c10f82c7005640341888f9301c22e9469c8f4e858f159400841f3812a12648bc861722b619c40f942c1812a12648bc82a38c2e19c42ed882484532a3c977837683df069c398857c81af01d40cf40018f7a1e5c00040838ce207bc06b80830022025424c91790c2e456c0f9c5db035e08a40cf41ef8022025424c917901ae01c40d7c5db057a111c37f84d0830319048cb8c9481af19c406b4107809a060498540d78022185c04a849922f215144f340838022025430b867509320a2c8bc8c9505a6466200ac3fd2409004600a8011007e3fac0418d031dc9020e0088015007e162a00ac011007e06bc80c803f002206bc74f8671005638746ac8d5505823c5400a828900ff0dfc02e803503ae09bc47f878f0f0e1e2c89487bd0eca1de414f82a3054201fc118840f05ad01fe13781d7006a1ff40f9807f01ae0d0c083876a802b00fc74f80b1191a1e1c85a878f0ede09e40f7905d007e3a7c0588179002a020c7d84015807e356c6ab801483df00fc70e8f15058e09e464681d70f1e1dbc3de803500be01f40f79161084a3dc409e814102f619ba0f7c27903de107c486907b1ee2020438990751a9a4c9c7d842c7806a32343c787bd04f2075c0f982f705ea01743c5877900fe44a415082a302f200fc6ac8d550e42041c86142c1835e004401f8a54835f4c6c33886170bb611ac8ad82c1035e004463586710c2e08762ed846b24aa01ca0d7d31b035e0044015821d0ce2185c2ed846b22b60b0615a8075150d08768ad829f1af2087422482fb1192384a10ec2e10ce2185c2ed846b24aa256492891772136102a0d7c011263606bc77a84ad265a408a0d7c011016209e433886170bb611ac15e925522b6))))) (q (q (q (ReplayFast.packedGroup 6 0x85c107413585660e2206dc011032611f42e185b909b6188401f80930ce20a3c00384cd002a023e27d852e802b19c430b8007002a100400881290b86036c209835b06a60d7c93a90e5266a036c3388617000e0054200801109b600fc094841306a6170c1ad835f24ea023c05c81bd0105036e26d8621007e024c00885c3002a001c3388617080216e492a816d051e0b1420b84cd077a0cf4449921b019f033c8f88508802b001c338861724aa00440a180db000e136c01f8015011e04d490c9204826b19c4151411989ce00ac08e81191ece417474b905f00720e3208cc01f098624dc87a88211caa367c74f87ff2465005606d8007045a004426d803f012e19c46b08129253e1af42f9813509c2046438f801505a6023c31d8bd317aa1d2c5e7413581b6001c11685f509b6188401f80930ce2185c92a8011025205b42dc929f0b86064c14784cd0682105423e8df10f6a04d419e81af0a9104d627f84d709b211da06dc0070ce2185c26d8621007e024c04780db086d04762c4858520e9036e92a86ed01750056015801501b61584058408fa0f6127c840402b988e419200ad0370e260052003c02b000d020e041848516d21d145b6408396ca2d843a18b5e800f19c430b808f24aa001c2008011253e00fc26d80830c42024c2dc85c309aa1cb408e84e10fa6104c1ad835306ba31341078135134618ec93983730b1e0fac1664135879a1124042900d0b1e0f0c28c925b09b21b44229411d8ce2185c92a84010b72170c0c9828f058a133423e8135041e486c10b8507019e06842bc81c5023906c65a583b51699067e2a18394832b004c26941938b860f8a0bdc54307b1028619780a082870b940a1415b8c3e0e020a5c49d088904d61a981fc823716ec1e2410588c2052a069c2711259028619c8a42811f00fc26d80228107001c00885c30ce20a141739319049647cc9768857077a020c13480531592213438f808f03421bd42d3408f8022001c1739319077a0ac2003c007005735840084023888a154200ad05d1d2e40dc82f84f5046e0282003c0110b8619c4003825122a200442e186170ce2188401f84db0126001c0478023023218f423e929f002a0944134804908f21bb40a2802b0e624932015c6ed0dd211e454784e104a201242dc8145133e0c8492682f309ba034c397900d0d4a139407d816500563a04936878f0fc2041478e84ad210104163898081074a0da47d94023820a0044310803f09b6024c003808f0d7a1c7c2e1825108f2149431d82d304a2012400c8023069a084a082c011002a170c33886170c7a0f948e882bd03e60a7c16785f30236001c00a803f09b6004494f86210126023c33882510b72185c374814506420a4c015900d020a3a9c20d8fb8820b13840158e8124da1e1c0ca8104805740ec77f40158c4200fc26d8093000e00442e18251050a1ed411e867104d201240159048800f0e14003803f09b6004494f8135002a02140ad872d0ce205ec21b89a30c42024c30b92550e62085c11f84e1033e17dc0c9863b004a140c17c853483272c3c58c875d1635056e33882bd0bea0a8a00ac007070a004401f84db0ce2078c30b815b0e621cb40bd8a8f032610dc012871f22ce4bb431d82f9002a0bfa0c9d07b09463c720bdc72d0ce2185c92a80110b724a7c310803f09b6024c08c8a8f02f61ba48c1417b89ba07ac05890371c0e1144286415b826a19c40ad82a30109056e003867123a2185c1f28385002204d42e181f3059e046c31e86bd06ae0864042411b88fa2c0428b8474802b13441058b84800f046c01f84db00224a7c09a83850622001c2e186710c2e021415188350dea48148b38333026618ec00a80f115e217dc0cf4105810241d2078c4e10209005615188350dea459c44180150c2a0f3422482cd0326056c0b280f109ed046e09a80070ce210dc04240078022185c33881350ace001a082c311010a036c8064007826a0e1429486170dd2001c31d871f010a1be401282cc81db0b0459e40db8ac2007c0408e9e800f004401f84db026a0e1429486210126021418886170ce21bb42e1863d045207ac26e84810dd21b6c2dc8621027a036c003817b05e9036e30b8335066606bc03b81c701da087a003c6ed045207ac26e813d03fe081c0f181f30e6e1a6c08d81b1039e071c291852d01da183c163800701b601dc082871316ce2d648528b5483630c4c0d84229889e0fc419a82288a53004494f867109b600fc94c8119057a17cc270855716210e163388011051e16e42e18621007e136c04984cd0c2e49548f9838509f611d42958529047e085c2c791f10342073a294c6710b860a3c162820f1be218541e48c4f0a4214a40e8452b8c2e19c400881350a56159e11f85f5033d14ae33880110b860a3c2dc8621007e136c04984cd070a0b141078df10792313c295852303a1155e070900c870b19c4008828f0b72170c310803f09b6024c26682c5253e04d41c28085054620d4902801503c626642ab80d12645155e3848557039a1604299c53309cf139c0b781751e6d155e384837f02ca0f2417f85810a6740342618531a1ea13e21c2c67100220b1411685f5070908b6338861704590e1633880110b860a3c30b82c5041e0f24154801507090aa60e38531039904d601f84db00224a7c30b8cb7050a19c412582d70b86) (ReplayFast.packedGroup 6 0x3bda008c2e10022005424c840522c648f487d817d005602c4012806301263c7c7bc8fbb1c4e01740064093800e12ac0a18f231f7e35a47be4063a0ce12b478640259fe63f8c2c28024805700548d8802f0932001c145842722c605f487d923d080a0b84008802b00c6127c05980830cd609b458c40839c623e047e184511749018e03184a31e1d018e0318e191e2240fc7b78faf00ba2a62015c24101061edc0b28587012619ac3948c1317ba070c600802b0732305a049cdf31e92114421a408389423fa203fc7130a9900ae5ee82df0056300200aca230029018e3358d62807f323486e839a80570e4c8b48bf0802b005401f82e10022001c03180b1005601fc72184af1d5901fe646878d21b6001c13c80dd0736079a031c03f000e018c75684ab1d51018e003803f00c638ac2578db680c7005401f800705120b84008808300c6024c6b8807f1e3d024e003828905c200440418063095635f403f8f2281073fdc2558ff2802b00fc0038014807f0b840088007007e024c04184a117b63adc7068e3104f20202041c4a10105024e01f84a105c20044003808317b60a240038eb700be30747188a3f1ba2061c09e804303ae09bc04f878f0f1a1ef486d814103061092041ce791d6e37ca01fc00720dd00ae6f68ff31cee00dc0bc8713141d00967f98ee51f1235a47a240159e1a12bc8354011a1e616dc0088093002a0a3c0158d61010a001c2ca802501060a8c0e181bd075e058c984803f0369009631d86bd0e3e0094169402b81260054147863b04d600440038d61010a165401580830546070c42b83af02c6060418880df07fa19ac06d402b86e61af4169871e802b00440498d61005602140038d610b8647cc2ca80cf075e2e0400a8083037a08240b6803f893a00fc0118461036100fe188803f08a2375407a8d98802b170c8f980cf075e2e040038d610b2a1c2435e835f041222cc2098c570e3e0cd41f78699002a18242fa81270572127406c843f0a22145c2c48b4916ba2c7c5a9841f05d900563da84b9007e005428585e30046183c24e852d0ac6408a00ac461022600545e840cf80a6001c6b085c323e6165438482a30d7a082438f86990df62e0406786090bea049c151849d01b210fc28b85890919033e15187b5159212e4246852d002a415a015c011010a170c8f98011000e024c2ca870900560a8c0418857075e070c0de820f2436057c127823f01da033c20384cf02c503b60768f51201e3a0c0b08fa2819f118417d847a8057170c8f9801101261b6c35e86ed0056215c1d7820f243608fc30485f50886046c06788b3082613c419a850b01b212740c080b101e2070c0df853681e32bb4577838715d5036607884e11621033e1d787090e2e101c352833d01b2033c0de80ed097205845a440ed893a1624299402b81261af4008802b09ba1c7c37d8133062100ae2e180930dda1af436d91f30022001c2ca87090e2e00ac11f86090bea03b408d86a501e6055406c8119093a0586070900e81b305fc06c415589fa10fa079c6db076e0aa41fa935f067900ae35e820f1be21ed425c802b0792058424688f50a5a005407980e101d9041e0bf815e80233584008402b8df60ecc38f401181260a1412585c323e64c640038a23036e0b5c083829f016e00ac84c87e91c1e2e04101898f02aa3adc00841559c3603d46f1402b800e024c14285c3036e041c12582d70f6a47cc51192dd06060554015819308c231320aac49d02aa3aba0c9c4610882064c2829386805700ac2a741b784964bb42078411081221440ee82bf05b1041e049828504964bb42e191f32632001c51182d7016e041c84c88510fd22e040e0870904960b5c09380b725da21440ee82bf07f21c7c34c90990f6a04f40db41278162049c0e581df21ea16140a181e7895e3c7a0efc031007a384a0dbc49d036e11842ac41b78b2a1c2430785e3002a064c0b2811d036e16246048bf70e9630320dbc589176606dc0e2c4a11b4906de228807d1cc62de4746411d8b1243d4018803d09423862083c24b050a170c8f980071446024c38487170dca4b74181811d0c1a313408381b7089211842c08211005e07140e581550aa5071624e84e70a61047612582d70f6a37c4976811d039605540e2844908c2154a0aac23302a9072e2648ea8823b009412582690e1212740e284610a4e146c08e84e709f2077c01790f4838b1654384860f04560afc1fc81930232139c29d4193802a110428f81ca82f709cc759416d8106070c0de815f036a058e57c8af70e862bf2083c717000e16541a0820f1be20ecc2d28161020d050e2c2908a826b05bc79e4107820e12fc0f34129895e407a049cd612532001c173829104d60b14049808481bb0204845409386220f7404980db0cd61c4c5b540db9d120204816409385720bb43898b20807f0ae41768c8315fd005628b852d0881004624f9070800f05ec30b84db0c4200fc0498015000e025c33880110b72050c31d81630d7a495406d83151346094c09a81a5025205b42e1858f23e20f2c29c91d10a06037419e417b800e005430b8671026a004426d8621007e024c92a85c30c7a11f40d2816d0b72163c0bd808f260e1a94375833d042e0c1493a854a8287001c00a801109b6188401f809301b6185c338813524aa170c94c91f3034a163c0bd930722ce)) (q (ReplayFast.packedGroup 6 0xc4431b848308960c74389844b01fe0a945ef406780922ebc0338069002a0a3423c80450d0a021c0c4824308fe0cec1e78193035d021e00a828d0092248c2f885fd0d0a03e404284790b6e118c0218311053a1c943898479010e3f2c252858908963f3c2c78c0a810f11e404382f717d62fbc225820c810f12747a74043810e16dc7e68043124608c4042902504361c3c5bb4049809202b400380c5237e12840b040c5818a127409440ad810e0122035c16f248a4892024c04901c6051402481c1009201ac24e80ad1f9646fc1bd40ad893a00540568135203a4a147a740ad893a05140c381bd04fa0542024ce831dea01ac0a280ad1f9a012408d81b0815b0514812821b04fa1dfc0568f5080d706ec0d1800706d605140428007028601ac8df80db1e820dea06dc31104de128406d41bb810e068e0a281bf0376005433281a3094638fa0d1c1a30383012408d81b2837f06ec22580150d0a46b492c41bda03a127c8df902a837700541888e83204a09dc01e866502f24a9a0dbc4a11df5068e1888c5309460de425d8ede82c7127c0b141398272068a0d7c333028a248c0e385f1059e46820a1c4a3093a128478d4135a35a1a12044c089242103e65d7806712460964122814508f24df466b8045012a43ec0c2813501f2412c07d847f014a0ee466284e50676167c17e86a507be1c2a0a0c28d073a1a12023c065008e04e496b402b802a0a3401540ad830e054200ac0ad14f60052056c0ad002a02148df8010815b005453d80ac81ff40547cd83a11ead02b600a8007010a03fc056849d0cd6407a07fc015010a0044056858f1b1502b600a80850022005481c80879dea001c2579026802b005404380ad204a088c2518ef8815b050c00ac087002a249c0568087210a00540d981450096046a056ce83010e0054056808501fe06bc7a840ad9a2a11bc0a286230096021433390270b72132c7a082510b92203403391af24ca46a428890f90a461bb405690cd01e10056043836d010e06dc1118141237e00520dbc087210a05040d9c49d24b1050604281b30282199c8d69026836740640439085085105067e68e8323fe1e3c43d91bb01090246251849f1c89021e04881b3010d02460488141010e118c0674141810e02440a090410e4a02143369041236a0c420a0c0870122118c042870f124608c424e81411f95024604380910367128c1bc40918366024404384a325823bc20d9c091010e128c6388049028a046c062c49d1de502460488e7f135e342c04380850cda188c2518ef12072039c1ce9015018a1ca414c8bdc8123021c04880e3893a3a048d683aa812331c4043849d09463bcc76f91ad10623bea043c085204a403c071870f010e410496c8fcd04d6086c0218b770d3e18bc1188449107e02443ff8139159a3d42043c0e3204a16dc0d980871f9906ce058900f08f216dc49181351f9a08c47a8821b05ee212456640e3810a40948078c711dea3a0c0718f51036606be13b80f681c706bc0c38139201e3a0c812827701c605447e641afa01e31c477a8085204a06bc0d9c667204e46b40d8c4a9203106be042902501621c44741827724d6403a0d1c30709e50546936878b0ffe1e3c3de8047146e471c22484d902a1038e0a28f410036038a0cacedb1d8e2e947834193881a101c19e418382ea05bc21c8f5082f70c2c1aa408980d60ae44308fa703660884044415582aa40320b9c369128905b67e68f951ea20234794416389463212015cc870055058677d815f895a40b20aad01b1e9e4d347c94143a04a127480e4141808616a45bb4135830a04e442f8e02826712747404127827a061c0e840c199c603040fc411d990e350208dc25108c90466198832f00ee0b8a089c1870ee1042e0bc92a90375041e0cd836f020d03ce22b8f5481e319740d79142804f009c0ca40eda0e2114471940e981d21e742ad40e382720f8201fc58501c61c2401f8011093e03b413585c1229649947418c8f1ea103b6008849f007e345404e85c1092a037c32040e380224da401f849f013a345406fc6190c360e4201fc011093e12ac01f40dd813a17043fb846d0dbe1b6c305403f813a001c6bf88430516001c756800705120a14058803f1fed027e01a80248127024c09a8e5a812705d40b58e6a800b09e40024063990e359a008c01100c6001c94a87f880c7024c008809f20ce3eec03180b30e2605c406e8ea91a7243cc7bc8ff309be45ec68b855a81bb018c07a80b280c7352c754803d1a963aa40b790231a963aa46b98d6f195e018c14f912d1fe5027e0038093013e03748378007016612848168eb3144634e404140dd81660374250809b1f861624389817b19d1037604d89d30166404451187130239027e0038d4b199a12840498007205a288c657809f1c620a7c4648ffa81b3322c1448a06819f127480640c58e724bcc0d18b5a812712ac008800705c2127c8359027144638ac01b80930162027c7fb826d018a037475640c5800e159469c8fbf004a3df204fc9f10021024e00380111afe0a246078cae80c732bc15582a721be0c62015cae110c1009617b826d15320da40b489830f6200043d640118022009477a84af004a00440039026800b0bdc0b98c8d0f161e5c3c390b50f1e1ef402180c301c603a4062841f000a042c0ea912e804b004400ac49f0946) (q (ReplayFast.packedGroup 6 0x42c24e8105093e3c5a082c67908a2011c2308a9d169601cc33684090209042e24e8451010e4cb478e8ebf26963b4a082cec903b23b7207fc4a301c6031400082e1009a114487d8e51256e127407f847f0cf2087207fcee309123bfa022c2e10089038e06280010946114425080e31e5a458c2028d3902fa0652071c45101c63b1c70487ff101e2a2c79740e39ca23b5c1a440c58002114417080e3018a0abc02f40c581c603fc8ec931b093a031207fc091093a038c996813081c7042c08282e1022a0474250849d01c627c48db92950092218407f8c81031e1e1c85a849f01662ef47e1411d8942127484191b70151046e24f907c822b042c082811513e2000424e8451083a12c4170867f0f7200447538c8b2422118450382550dda0a7c13586150ed239ea08ac49d1d4646dc1ed410b8002114402f836a820f0a1412583d112250416000810504be12742508ea4820b0004082825f0942127c98041058002097c1b54101873e07ea07cc6ed077503be13882750481036e8cd879a819f00d40198f42815312847264001815200046fb934705c2127400c8df88153000406d80ef019e02a425880071eb102a624e80a8815b4c7c03140a99d0200c42588007203a02b47c9816f015102b67408031015a4652077c00101b603ba079c0df106d03be24e80dd8942407a056c49d0962001c80e9327010a02b47a740db81b64c6c06e40db81b600041d440dd81b6000409640db8002036c44780f281b7000406d40a98152021206dc49f09460b8400c8ef68087128c0db40018002010c06d82e1055e308206dc49d0d99010e021800101ba223c06d40dd808600048fb80db85c21284006884a81b3127c718400189420002060c9891b2d01d606481128033115c94685010b1e2a7403a8019034e4a3c23d40638a8a06ac5478514805b19fc06e40018086000417080d100c603e48db8bdb24220a9c94a8861236e01c404b849700a2347c8e58ab1097a00b408a80ef24f2111c2f4843280c7025c018849d00c6036406d80f900e246dc908886119164a5463c829f031e04047e18bcb02ce09dc05980c11f0104062c185c908ae464413084d9190209dc90440db81b200c406d921119164a5414f89f10b923f141308bcb1e09036e24e9083227e446426c8f770f724dc483f40d981b2036c8db9211252a0a7c07f878f0ede127c88a8ffa81b712747f8827d0372421a06cc0db01f246dc430818f01fe1e1c24f90951ff63f0c33f918704de0bc40b380d91ec503fe5fd88ff04de3e3207cc49d01c7127c3dc907e81b7127404b92950332420c24a849f20fe04bc60d834f0a8a006c1558b1281a30b8415740018946000200cc58f251a1404472800f003221ac3bd40cd82de43d2062c49f1d4100961b880d10b7a0a042a28107019a4c7a000c043000212c4170849d004a019c0068e471e5a44f49909187001e1364763937106c900960128e47006203140b2816f02ea3b6c46d8ec6818b02a479740ad82ea02a2052c27f0215009624e80a500620094056816502de05d476988db1d7d02b624e8f1d0153162438790f4814b1274170800d1c810096170800d88aa2a7433c85db1e0611ac039400185c2125c028884f21da382c87d92b704d60a0c5588165004a3c14000805d093a02a40068f75014a3e0a006c0ad014a00347fe40ad801a3fba054cfc5014a3ed2000ced91d8a3ba401980c3256a0bdc3d887ad00022a62012d0ed0506014495b849721f6382c25180a9004a3b1c24e80a51d7d009601980ad1dd6009478340ad814a127464985a3029502a675a8ecf1d961c548a48234814b014422b86790bb62a7403984cb08d5019e78d80071e31011e99680a480871284170804700860b8402384a300cd0296032808988c22a72043c17d033a151446b921d00d22a3c4a0406780ce127c787406982fa19e4207828701560b7c21d847d26cd019e996849d1e15019633c85db150e01cc00d82ad07e611ac33084872505012e543800f0149012633f80d8808f127408e90e7093a418c8db906e808b092c33c81048087128c788403b8e2a00ae91891c6802b01140158043118a00540998e82802b011c81c8015008a06ca00ac02b007617240218251009229ec00a8665204a3d4413b80f7010900ee0228047207206cc023802b14f600543328fcd204a00ec13e818301461e3c43d82ef0c5901260c38138808f00ac2388a7b008600541468145008e09447a085c9232234143da927512b60c241e383b108fa11fc34285b90595011e023802b210a01140a54047805629ec00a86850056010c4628e8300560c6c53d90251f9a408c0428f5104fa1302021c043008b00ac0258015008e4b2a021c0430056005453d8684808700540158045000e021418d804900864652024c311002a19948128f5102023a0a023c5f111f101162378a610bfa24ca021c04b051a11bc0a2858f1612067c11783ce80570124003802b202a010c81c84ab202100ae0248007008600ac0228499186643cc6a58d3904860c440b2808902da40e49a28449093a0552015c047008600ac85f40479d0600540428043008e3d4481c8065028a3d0425c8fcd04de331a024c04318e2342c0a08014805700ac021c043025a403a021c0430092011400a84630b6e11e45d7808500b6019c0038499186632cc15c88bf0152) (ReplayFast.packedGroup 6 0x484841f980023dea0f9c001204907c6000900e83db000481341eb80023aa20f3c0012119077e0008e2683bb000470941d5800241a20e5c00120b9071e0009066838b000483641c380023c320e0c0011ed106fe0008d44837b00047bc41bb80023df20dcc0011b9506de0008cba836700047a841b1800241aa0d7c001211506ae0008e2a834f000484941a38002408a0cfc0011f5506560008f38831b000476a418380023ef20bbc0011f7d05b60008f8882cf00047dd416380023f020b0c0011f6105760008f9482ab000483c4151800241d20a5c0011ee105160008e1c828700047f5414180023a7a09cc001203104d60008d5a8267000483d4131800238b2097c0011bf504b60008fe2825300047f9411d80023f3208dc0011bd9045e0008f44822b00047fb410b800233d2082c00119ed03fe0008e9881db000474140e7800231b206ec0011d8103660008f22818b000478f40b780023b92059c001192d02a60008f14814f00046db40938002390a048c0011e4101ae0008f2480d3000477a40678b1e48b201dc4df02ee00ea031c3fb1601000625880010097288c00a40439e120052014c80d0b7243e2002c07d15c90006002806700860004170802900960a1c20292b703123b5c82080ab12a2004c20784b10b1e0efc98f81d1039a229c0a3818f00c6112c00b8dc91bb6448c6f54063881e07340d384a100c63894034404b8052019c021804b000101a633c8aac8097012c25880071841012e24e8d9f04be3882014c00500ce010c00082e100524adc007804b089225641438189015611f495b800f0026103c034929526464acc035815c80d34adc00782870312012c224844108860bec8208ed7081e43dc03485df01220aec16d85f105a90246981868a80d33074430818f094237844688dd080974adc0078287031202ac17d847d00263b5c207804b252a4c8c959815d00d2103c035c2fb08c2426c221844105aa177c05b82e88097128402580639bc207646e8402980ce0b84014804707a64a540b1402980ce010c0008029265a4b24258800700c601ac2568d9280d7001c03192c904be12b46dd402980ce010c000802900d603741b5406ba36e127c03140298086000401484a11b4a378471c8fd90b1201aa024c1f10af900a617080010086019c00280490052039c20e8090805300a42508da51fb2024c2454091896219fc0088dbf095a03b2014c4b1011200a203fce950b520852031cda304be38ba014c41d00be0312002c067008600a400284a303d90016033804305c2001425080d9055e127c2518db8800b00a4002817d033a2cec4238013014e2a3c2c78b00800b019c01480050086000417087b900c601fc22584a1012237849968dda812309d40b884b5096626ea03fc091094601fa048c41d1ca2128c1a8407f87da36aa031c7b9069500a600280670086000417080910052018c03f849d0942367c0238da480ff00f412f8e2f0b0601fc71b40638962018c059849d015102ce12f805f07a6005a048ca271b3500a6000804300ce001417080290166024406ec25f069502ce000804300ce0014170802906ce00040218067000a0b8412f84a1055e38d2014c4b10f7203742258029031a133c3928afb09421c5405940dd80be0932059ce35265a005a014c4b10052097c0448d9e8053022400b400580ce010c000800522c634e40be802901ba07b40598dd71b8a160c6b440dda2c605f40b28d390962001c3108c1d094237840b983828053019c00291b1001e12c400391e30052019c02180012362003c258800701ba112487b8c2081bb458c0be8d390962001c31084a11bc22e941c140058962019c0218001083a037406280dd1f4a12c4000804300ce0b8400280dd007a001c07f8e310b0601fc71c40ff81fe12c42258105095e12ac6dc4105800e4a5400f84ab1c450376002804301b9001600084b105c2010c0338007000a04146d284ab1b450416258800701fe058c2588007020a12847064105807a112c25880070942378471182c32421001625882e100ce001c3dc836b0086045c170800100ce03fc22580051c0e02242c7818d1c1e162457a400589620b840008067008603fc00384a11bc2307c08380891be600146e840ff8962001c0e280ff1f4a03fc2588007094238c413980811c7103fe2588007038a1ee402f40c58cfe031206ec4b1000e128424e83d31c4503160088da681530f4c6cf406780ce010c00084b1027e0d1a033c0430962001c97c40438086019c000841d018a010c03384b10151010e03380010962037409f8043265a06ca021c4b1027e010a06ec0670962001c06e804281cf0b84044c0890bb103762588007093a46dc06e40c58962128c24f80e68153001c9a7408382de122a033c0670962127404180a9000e4b248ec811a815312c417080670f721fe403382e119161044194807118f2321c06280830f7202a414580e38cfe416a041c06705c20abc06280670002114417085650f72020c76b840f093e12847e181d91f01020e1708001018a019c3dc856501c6394404140e385c2000406280670f72159407180010107127c05984a10105038e0c2849f08a202cc0718fc31d763e2a071c49d08a212840b8907f08c22bca033c0e3094603fc258849d0c92019c003849f265a3c9a07fc4a301c6031400082e101fe)))) (q (q (ReplayFast.packedGroup 6 0x7c04a801700a20054057932d0232168c2548134808b004c10c401f81da004e00b862b002600642c78679065a168c0ed4013802e18ac0234009800e017c0f980d3033a163c2a2857b0e5a116427d933f003e0024022805f002e001c01485c508da026c7ed8b13036609dc14c801302ea2bac696843102fe0564274910101620c5c1c540d38432017e00b805f0b1e06742a284590352007c46b857b09f61cb404e846d0cf2171406980eb16ad034e04e8679213617148d4405f802e0274023c00d004501162548045008e005c2368017184a138c274801714c2125c09c8a9d013a02642a3404781da011625480171c1618ac0738065028100f63878ba6803f15140d64017802e4cb4057801f007a005a00fc279002e4cb400b801f015e00f622d85930546035a00fc219008e001c12f802a802f005c33b8017003e19e40f8401f802e19dc2548047007a005c1218665040604cc38792ba802f011400b8293003e12a4256901a803f44ec00bc05f03e2011c02f80170b1e0cb400f80d301c312a410140d38e4a02c404d82770e2a09a200fc047003e026c00a80e101a607ca070c18700a616e43d2813a802f017c0f8804700be021400b81f3016209dc04081a2802f011c02f8085002e07cc00a80d381c2034a00bc01f008e005409e892b2662136407881ff002e060c2c286fc81e309dc070925a81a728dc08e405f808e02bc511805f0396129411681c680bf097c00b805e804702bc2548022808f34a402380f101a6007c09e92d5011204aa09dc0cb000e04f40c3817b060e1a9424d88cd067d03c600f80470b1e04f417080d3030a33fc87d89ab0276074423f88a70342389416880f081a7092c023c21904f2001c00f80af053a39440268185256e02c4392804701a607fc0c181fd032205c41b4871316f60dd45c340d38e2a01dc2d484ad01a6059a03bc4ad0251011e02692b7027a061487d847d1ca20b8420c8b8120aa4acc195832702760ddc12d869903c20fa40238076853b12b40f54295894a0502069c36901a5096e12d852110c90a462768ba10e4a0c3200fc01f008b348c003401f803e01140ea859320e612a496d90608503124c8a34045808a007c140932d09524032140d13b045b4cb425481ca808b007c02281c122763d3207fce690109011600f8d29008901e689d8e7e808b071c02280ff23c205d43c690db1cd20712022c1f1038e01e440e8045038901e60e380af216a01e40cf822d21c101e617081bf00ca12940e540459cd20a540b580b10502067a00fcd29003e011414881f900f202bc9968017053a086c02f81f2853b07cc03c932d002e35d4043829d03050a4600f802b895a07fa00fc2910056007c99684a902950a8e33d84c4805700ac148c293003d06a60d49306805700ac00f825f054500ae152801f0cee3cc401580af09520a42152c02b003e0a8e996812b895204e2015d13b003e01141258059010e137c33c932d0b1e0cb40ab812b02c204cc0a1816b0e1e00aa095c44d1c12200c095829d974a076420780b084974cb40edc4a90281055e2c786790506092c0ed8b05140e0b640ab847d260e389200fcd29003d0a461488e80803f007c12f8219895a068a00fc01f00e712b40de401f808a12b40f580790346137c039801f1c12200486d821902ce05ac568836084330a041c780b1007604a2039c67909be0864106804700e6059c51781e702d6092c387802b02510a6e33b81e4808b34a402242938cee36d2022c253008a0a36254814484a7022c0254045808a0a4c14691ad04a6385c6e38de904fa05d454a878d21b637dc22d867b0536473470a429b9cd2386a129d1ad05260a6c14991ad051a011414e8dc304a645bc6f242538b42094a14ec25f05270a4c022828d235a02bc22d909d0bc2124c04a86770bb63dac9968d370a2e4a745bf82b5017e1982149c28d235a366422d867b26290a368d6932d095a077a022c04505260a3214dcdcf05364cb4717429b947e161471b42938b2602bc06b42918b26035a147c4930f090a3602291ad025d0a160dd80b10076045211cc70304720b32095c15d025605b2140c17d05c219e4143840f08760b7c055847d08fe4acc92a909a84af095c00a4279895a071a136c48f0ba509a614d8b1c804b0674170802484b30054097425388ba17842ed86770b8e0d8c30540d78cee34dc23f80d6825716a43de887b21b209c40958489255a0a7c11880b10cca103c16e40d78bb6035c97342518516327a127cd33062e1b3c219424d8b5218a2122c189050e327a113c05f08924c4a078c22701e10906195824080cb4cb4032423f84f208fa01fc55f007d033e2da845e814300dc067408f8a82023a013c327014100860108026847b08f412942438ce6001a0fbc46d03ed090619187f084030bac100423f80720cda039c67900e506065e580b0804b1514012931e81ef199c07b40038302000c058423d8922001a0dac5a10e45000600081b4811b000404641818002060211bc00116e508ce0008e4a845b000492e422b800235f2114c0011889088e000908e8443000466e421f800235da058c001016108760008eac843700047554219800235ba10ac0011af5084e0008eae842300046c1420f800235fa106c0011ae5082e0008c9884130004714420780023fd2101c00120ed07fe000908883fb) (ReplayFast.packedGroup 6 0x49406b913b0621035e9698d8d048a040c07880d70166030c26f81d71a1a0a3c05140b581b2039c4628051247e059405a80e481cf1c54876826b01ce18b43328b1481cf042441e40e5a1da09ac02884690e4604ac61285a10cca136467d812281b3037c07b929b048a0364073803b0e2a039402881b5046903de96980f6825711a43184125811601a2069c16b03d101e603c913b01a5048e4fe855481ff03fc05741218cce4aea08fcc870269046e4fa8c4282330fdc3c440038006082a089c0031df1040e0018dae81f3000c0e140f780063ad2078c0031d7103ae0018f0681cf000c76740e580063b42070c0031db5037e0018ecc81bb000c0c640d980063b2a06bc0031dbd034e0018e3e819f000c76340cb80060372063c0031df5031600180d8816f000c78840b380063bc2057c0031ded02a600180c4814f000c79340a580063caa051c0031de5027600180b68127000c7754091800602ca03ec003015101ee00180a680f3000c049407780060242035c00300d501a60018a2300d101ce001806880cf02c400187150076070c14b8a60808b1604022405f80be000c0ef812f014e12940a292c9095606aa02fc0030452029c3dc812e80bb000c06e84df038501660d281e50b224a5c60d806f22da0adc95e851d00cd015622e8f54801316a441691c68007002400180498b26273a001c049095e000a024d13b001100e625581ea802b12ac0ff4009895e002400a805e805b11342114015805a00e42578014808f09ec89c404582d6030c0c4840f039a07440c7811f0f2900560168009002a12a40aa4015805a00240f6801500b201141e9817702d6030c26f80d5237e06ac01b8913001e4adc8d880b104461c5414281e901d20a0c1a24045811206ea016ca7f095e44ec001c00300123a2200ac01519be00b400a403980060024257821c805b00242af84af0059005600a80390006124c03c4039802a11cc94b8014802f05f491d8358802b12bc00b4003895e002400a8039000644ec7ab80392276131c80a4015807244ec02280031eae005401c858d134e005401c845b1e261634280813d0a7a179c5fe84d9011217d46c78d8523fa3402022c039227612a480f40398012085400181bb002a12a40448154804709dc0f94015895e00540048023036201cc023822280470024256913b205900560048003095a3e0426381ae800712bc0118009002a017401c8055044647843c3878b216a1e5c3ff800302ea05dc25680c3029a06bc0c7858f008a06c43b281d3042a382426f8449089a03940aa811f019e1404024404580460024256802d89520112001c0230012015411191e10f1a436c3c587970f1e1f843de820f042a08ac081801501aa026c03b842b01be358423684d909d2045411981d702ea44a40f682a1005a19fc058831700064da417b823f0242048c38483a700fa1574201876117d101de01180090362137c01180090362015411191e10f161ffc00a8039084211340aa83d300e707b433f8011034d015601c80551465017e25681ae80ab12a401180090f1a436c0238017008a05d473481a6808f097c0f6404582aa06bc10a8018802f005c0d84023a27612bc011800902bd008e257859308e6480c2398009004600e489d90152062123c4f1866513c202147e9870f04fa2382011c4af001244ec26f877d206202143878046802b008c04580150046011402f80550012380202fc0450046005402a84672182379202ac681162901160228023227637da023c17514b1008e025804503ba00546b0804b002a046c00390c103550056023802304b20054511813104ee03da00ac0470046011410481d5002a43041034023808e01140048259042a06ac0d881f510b2008a023d13b0012011c0458e00808f011c045913b1bfd011e045913b008a37dc0ba803913c2379413e80a30f1e21ec1318084808b12bc0228a2301160962022c41d002e02bc0d58e010b26089a021c1790d4500ae0dd8021894e052a00fc17502de0652006c09700f5002600b80090b2609b2004c017000e00240068d7500320382006c0070056002600b800d0012004e275858f027a049402a8dcd08da03e426585370a060112004c0090026012c01080b104fe007c3c390b50f1e1dbc04d8001257e010a010c017001a163c010805509d6032c09e8187022604946e680fd02f6031c1808961008b13ac02a813d1b9a163c09280cb08da32a4932853f08fa17142fc822f0e5a102a010c013001a012c0218021265a0a3402e816f0952050c8d3814a80870034996800909520582010c0af002e003402580570b1e11b4996880d0b9210bc240847d114e04640c5822f0052085c39685770a26144430885dd03263f4419e400d8026026c0048017001a010c0008045095a02c40528581027a13ac02a9265004203e418f4045802e49a40064043801a004c00b8113008a12b40b780218036010c0ef8031027a13ac23688b903ce008438785370b0243d2022c009095a059a00ac249002900360098045001a09f403b400d802e004c12b809d003e1e3486d804700e6413c00b84a9043200340a84047802600240b3819502ea39a40b14045802609dc0048013002e095c039880d09b2007c3c6804521b6004c0ba904f0ab61c3c0f34045901a13640b381950f46491a00fca9511fe06e2009c013008a)) (q (ReplayFast.packedGroup 6 0x2600c800301ba01a4008800700ee009455880f9001200ea012c019000603740098189030a02c404f80ca8033000c06e800d015216140348011000e01dc387801880070034054858500d2004400380770026000c0be817f00f202c401880428007000c07c80251fb6032a012c00d015216140348011000e01dc3878013006600945738078804b000c70580f88007003405480690022001c03b841d0006200486d876d09b2017409e8f6100f2097c0394003802600dc20e8069002202440018025013a00a402e8ebd00fa0194039402980d2004400980070b7200dc0488003027a014c14885cd018213640cb819b1d7a0d0c03e4025802601a4008800700ee00dc2d487ed238e1f3c01680cb09b2112403e80c9027a256400780fa802300f4008800d01490046008802900f209dc01280110cce1c3c00d8029122e01e201ec01b004a00a403c8011007a0104022913b01f22ae40ba817902de032c058807501b9011603c803d00821e3c43d913b23b601aa020c55f00e602cc26380f102ea01043c690db01fd010603984c707ce03c201ec25f014e01ca008c041007a00a4022804f002203e2027c07908da462421580cb09b2275c0354011808a00f4008867f00e50046022841d007a01042af801100d50116828803c808300f400680a908e64164057403d822644ec03b4029804a00342558044804b031c89d80c4803b02dc05d401b803a003400d8dfd0956380200ecd2900bd006e89d805e802f08ec16f401380d201ea006c00d0efa004a006c00d0036005c0518013051e009403c401780360034009808b0206005c06f801d01661134014807925a6035c10280f08053006c0068013004b029c089401780360034089801d0166004c993801701e201e426f8041004a2a543c587ff01160f4c0818ebd014500960068067002f004c2498016803b337c009401ba276004a00cc07b00f200c40664013801a01cc006801301ba151404c801d0122000c079804b001a01ec048801d003201f4030801b00f2004c06e9327019605d40ce8545006201dc13b92e10f1e1dbc012826701390096006801b00f2004c06e9327019605d4025807b006201dc970878f10f6163c0ce801d0122000c012805701621c94580806b087a2a3c062815b0051004e00e804b001a01ec00d8079006202440b780130196030c00c807d00c211b4390809d1476203403b806b09b200f49704013803a00340488019002601f425380c4803b003400d8079012203e412f807701560074253808900f90076006801b00f203e412f8077003a03740b7804b00f6017406580c30106113403e81071226027402d826f026d0076006804b00f60f4c086807c80370034048804f018a006c00e80f90012016404380dc8013024c03b8e511dae027400480b080b3012c006807b01f200dc02780c5012601dc04880030076055c04e401d812a125c68f8e0b118a472c04e80dd047202c4065824f17e9006e039800d875a006c60d8591001a069400e806300b1006e00681a500360eb403789cb1835006e00683ad034a163c2be85010035007600681a500de348200dc1ed094e04e2006c2e10b1e007439681a5267e006c8f1808f001900760d2933f0036478c8eb85430a820036006801c8037476400d80070141006e00d847d0535006e8f1800f00360694656806d019e16443d587d1015a0b8405d81470392073c99e840d1385033e11e91d9014101b62c7823d23b206942bc850f014206943d591cc803f007c11b400d80da003c00d81a50b1e4cfc0a380cf05c20032067c58f0e6207bc580851d0859007600e800f0b8a132c55081f6816f10343c940a7a27634a4042870f0116040c0188121018d015e2e480572221028609f81f0811b11347d1406784ee01e2022c093008a029a015c3690231008669c90f3000e024c010810b022a12ac08e87b90251008601080b7014200ac0ae808d00cd00ae04980a1000e02dc010802b05c20dfc14591b10f72003c63c9103115602fe2558166805707b40bb8a23013e017a010c0070376045c01080a1000e02dc0ca917b0f9a1ebc0158a83012500ae05b819501420da4049800722c605940159227029d02de2b28092816b0fec05f40a1a0a2352c0584093816a028405580b701264a6c06340b783c6036406980a1019e03546a5817d01d6093c5da830f062e038405b83250d220da426f837d1669036605080ab04a2031a069c0a101a6352c07540d3814243cc04980cf05ee485c06340cf814202ac05a92d3019d02d605080ab04860a02055c00701890286828804e80cf046c8bd404f80e6011403b849900d201ec14590fb015643cc4278405019605f404e80a100ba02c406e82f701b60f02022c0b500ce02740228e51016a01ca022c0b500e602d4033809d071e02d4033809d009e4adc05a80cb01ba05ac0618067013a0a0c092807b006602c438a90ed01f20174069834501d100ee06580f90b52017401d816b0162011412e4067816a0364065806701f21fb4401887b049a01aa06cc0b500e6013406c92b70161036605a806701f20026092807b0e2a011c41f87bb04f6002426c883d0b5200d40eb810903f6265406e4067892e02d465480cb08da019c05a8051256e01ca05ad13b016a124c00b84ab015d02d624980d9016a4b4c072913b01e202cc49d8ba481cb) (q (ReplayFast.packedGroup 6 0x64239800b00224b12003c001000e004c00b8493000a00c4226800b08e612dc53f8149008a002496240138016001c0098021003a0522010c0070026003402280050062113400086490e5200446874013801a004c019801d094e013200ecd290001004e00090510002004c69484ab0069004e0008593027a004c0138a1680270014009803d02de007407a8068803b013c0008593001a0b840c38127003a4a4c02f84ef0015004e000809b05c2004c035816f00a20074255803a80270014226803700263af426c802100d209dc040800a804304f40008593030e049c07e83bd08e62e42009c8050f224b82008c7dd25e600a2003c005000200340038033011a012400f40078002001c24980630026016c49d816b00220012009c00700c60034002844d0026004621a800a800f00040028011089a164c0008473000e2d22008c00500220052009c16b00b6129402e4001801a00fc00280670042004c0008043002328fc003c585001500160028d89001a00fc01c80051b12003401f8007094a00b2003c06d000b003402b8593000e003c030859925b6001432a8040800f011c252802e800b00342558046800300040168065001a00e401f4001800e0014000911900ad000600280250002015c8e580128003001401180010021009693481c480230014934802a8003026c025801b001a1c3c01f80570b0a3f6c1eb80010021001e002804b0036003403380071a7204f408780b10026129c01281a6800b001402b8067001a00fc00380398956014a015c06703a900168e58013000a44d402c4005805600348ff878d21b6002c01f8fdb0e1e161466580388007001402a8002803b00740014023800a008a036c88f000501ae0028b0280d3001418840678006001409f4065a636000a031c56500050186908800280bf0014818405d800a3e5a02dc0051f25016600281f280af00140f84053800a07b2028c005199d013e0028d1c809b00148164047800a4042022c0051ea5010e00281b28083001480a403f800a068a01ec0051f3100ee0028f9a807300140ae4035800a407a019c005203500c60028f4e805f0014806402d800a04e2015c005023900a605e8002804f0664001401f800a3a1200cc0051d11005e0028e4e802b00147404013800a03b2007c071000500260048003072e02d405e400b810a001689d800301a2000c005807118f2321c17080131916104419480050512038a002c003001e005c006800b10c2063c908829f000a00a400a801f02da05bc00c401f8006002c013807118f20b840099211053e322c2088a2300360014018809b002e44543b7878f25c2007c12a8301048100a6001800900260b840058c8b082201c463c802710c2321c12382610402090200cca2300360014018827725c21e3c3c3876f216a46f2009c0030162003c0059211053e0034511801b000a00c400b8bcb017d003e001800b24220a7c511801b000a00c400b81770302000c0058861031e0b8464581470822003c0dd8127030e0c0400c80fc801f001400b8177013616cc44b823304ee1eb413082230ffe16842e58acd0361002e00687f8800b44ec0148033000600ac016800b0cca0b8400b8a23003600bc082816d002602c476b840f03124adc4628117001e04b40ec816b18f2009c872844923e20012017c02d001600bc001800d002e00e40b08167259200d201cc00304e20034332801301623b5c1438189256e003c55a8aeb02d606f425581ba802705c4009402f894e002c00684a50cf206ba016c02d0cf2002a015c00b0cf200a4005802b005b08740068038805719940018027160a059414182e1002e003482080b100564754016800d005e07fa016c013006a059a015c221043e004e13a802a8017000c1708a23003600b4006800b160a347c72881650026047c10881b7041a06fc22684348027000c01382831c760c6419484110025002e001800d05c2005c0058167055e00d62558176801700a4016800b256e02c40198035156243b40b2826b0e2a0da43d98845104e18bc1ea855a806b00a4016800b256e02c40198a23003600d401d800301621c5407782f1107a20740238bff022d00ee096809f038100d6014802d19fe09ac00592b7016200cc001871502e20da417887eb103a0e8c98883ff0b023462019c003001a0b840ff82af005f12ac111400b800600341708017001e0144026800b081e062414382db05be02e40c7802f043e060c0fc803303a900be118829f005e05b43e4819e805f08c414f802f020a045c096803382221604468402fa22a1f243e693570381002e0268017016200bc001800f156a002c3fc402f8306081c79981f88017000c908829f10c2063c058804d00a200bc00b80ef001605b40ca819f00fe4452005c36904ca1f2c3e687bb0f5e053c0a981690016045c0e08cf30b520402016c02d001a0a540f5402d80064b244308029001a07ac10e821b04261f7497a40298042084c010867f001a00fc0f54025835e1c4c139861c8033000c2908224802f000c89d82e1001a4a5415787f88027000c1418e3b002d00161648af3000a2ba2008c0311785002604b8003801234a400140098006022c008400380d6004c00c8003006e00d407c809d1a3e01ca001c0730032000c06e800d01521614004809d1a3e2c148208e5101f2059405881730195) (ReplayFast.packedGroup 1 0x825300350006002800f00024b9c0014005800200149698006800b00740098005002a003400f844d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34170 : (runProg 6 (evenMask 217) (s34170,get4 s34170 0) p34170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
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
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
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
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h39 h46 h52 h72 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R Z7634 u24 24),(R u1 Z3 1)⟩,⟨Z918,Z4476,Z918,Z918⟩,⟨(R (R Z1627 u16 16) u24 24),Z5749,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u116 Z2688 116),(R Z6827 u24 24),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z3996 u8 8) u72 72),(R Z7790 u128 128),(R Z163 u8 8)⟩,⟨Z1132,Z4620,Z1132,Z1132⟩,⟨(R u101 Z1893 101),Z6113,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2901,(R Z6973 u24 24),Z2901,Z2901⟩⟩,⟨⟨Z510,Z4156,Z510,Z510⟩,⟨Z1345,(R (R Z4776 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2201 108),Z6394,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3144 121),Z7120,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z702,Z4316,Z702,Z702⟩,⟨Z1501,Z5092,Z1501,Z1501⟩,⟨Z2435,(R Z6626 u128 128),Z2435,Z2435⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R (R Z7659 u24 24) u128 128),(R u65 Z28 65)⟩,⟨(R u91 Z967 91),Z4516,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1734 u33 33) u38 38),Z5918,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2753,Z6853,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1160 21),Z4658,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u39 (R u37 Z1961 37) 39),Z6162,(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u121 Z2943 121),Z7004,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z567,Z4192,Z567,Z567⟩,⟨(R u27 Z1377 27),(R (R Z4824 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2260 108),(R Z6486 u24 24),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7149,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4356,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1520,Z5177,Z1520,Z1520⟩,⟨Z2541,Z6723,Z2541,Z2541⟩,⟨Z3433,Z7344,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,(R Z7696 u128 128),(R u1 Z44 1)⟩,⟨Z1021,Z4548,Z1021,Z1021⟩,⟨(R Z1813 u103 103),Z5996,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2802,Z6892,Z2802,Z2802⟩⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,⟨Z1228,Z4692,Z1228,Z1228⟩,⟨(R (R Z2060 u72 72) u103 103),Z6224,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u121 Z2975 121),Z7045,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4238,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1396 27),(R (R Z4855 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),Z6536,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3268,Z7204,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z816 80),Z4402,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1541,Z5432,Z1541,Z1541⟩,⟨(R u116 Z2579 116),Z6748,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3508,(R Z7376 u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,Z7738,(R u1 Z92 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4586,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6058,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2857 u103 103),Z6921,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z478,Z4110,Z478,Z478⟩,⟨Z1254,Z4730,Z1254,Z1254⟩,⟨(R Z2141 u44 44),Z6282,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7084,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z4278,Z669,Z669⟩,⟨(R u91 Z1428 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,Z6590,Z2388,Z2388⟩,⟨Z3284,Z7243,Z3284,Z3284⟩⟩,⟨⟨(R Z878 u85 85),Z4438,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),Z5591,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2639,Z6777,Z2639,Z2639⟩,⟨Z3577,Z7522,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R Z7641 u24 24),(R u1 Z10 1)⟩,⟨Z927,Z4488,Z927,Z927⟩,⟨(R u80 Z1640 80),Z5770,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2693 116),Z6831,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4004 u8 8) u72 72),Z7809,(R Z188 u72 72)⟩,⟨Z1136,Z4628,Z1136,Z1136⟩,⟨(R u101 Z1902 101),(R Z6122 u24 24),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2918 57),(R Z6980 u24 24),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4164,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1351,(R (R Z4787 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2214,(R Z6454 u24 24),Z2214,Z2214⟩,⟨Z3158,(R Z7127 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z711 80),Z4326,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1506,Z5138,Z1506,Z1506⟩,⟨(R u46 Z2449 46),Z6682,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3373,Z7312,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z7666 u24 24) u128 128),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z4524,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1758,Z5957,Z1758,Z1758⟩,⟨(R (R Z2774 u38 38) u53 53),Z6860,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4036 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1181,Z4666,Z1181,Z1181⟩,⟨(R u39 (R u37 Z1971 37) 39),Z6177,(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨(R u57 Z2947 57),Z7011,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4202,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z4829 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),(R (R Z6492 u24 24) u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3219,Z7165,Z3219,Z3219⟩⟩,⟨⟨Z763,Z4364,Z763,Z763⟩,⟨Z1527,Z5209,Z1527,Z1527⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3439,(R Z7352 u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R Z7704 u128 128),(R u65 Z64 65)⟩,⟨Z1027,Z4556,Z1027,Z1027⟩,⟨Z1818,Z6009,Z1818,Z1818⟩,⟨Z2806,(R Z6900 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z4082,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1234,Z4706,Z1234,Z1234⟩,⟨(R u57 Z2067 57),Z6238,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2979 121),(R Z7052 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4250,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),(R (R Z4861 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z6552,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3272,Z7213,Z3272,Z3272⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4412,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1545,Z5443,Z1545,Z1545⟩,⟨(R u116 Z2583 116),Z6755,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3517,(R Z7502 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3888,Z7745,(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z4596,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u116 Z1856 116),Z6068,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2862,Z6927,Z2862,Z2862⟩⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4752 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2157 108),Z6357,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7092,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z677,Z4288,Z677,Z677⟩,⟨(R u21 Z1455 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2401,(R Z6598 u128 128),Z2401,Z2401⟩,⟨Z3322,Z7249,Z3322,Z3322⟩⟩,⟨⟨Z892,Z4448,Z892,Z892⟩,⟨(R u27 Z1572 27),Z5613,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2676 116),Z6796,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3595,Z7529,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z7647 u24 24),(R u65 Z20 65)⟩,⟨Z932,Z4500,Z932,Z932⟩,⟨(R u80 Z1649 80),Z5847,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2697 116),Z6839,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4012 u8 8) u72 72),(R Z7816 u128 128),(R Z192 u72 72)⟩,⟨Z1140,Z4640,Z1140,Z1140⟩,⟨(R u101 Z1934 101),Z6134,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2931 121),Z6984,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4176,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1355,(R (R Z4803 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u108 Z2252 108),(R Z6460 u24 24),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3173,Z7135,Z3173,Z3173⟩⟩,⟨⟨Z739,Z4336,Z739,Z739⟩,⟨Z1510,Z5148,Z1510,Z1510⟩,⟨(R u80 Z2470 80),(R Z6710 u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3380,(R Z7333 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z7685 u24 24),(R u1 Z36 1)⟩,⟨Z989,Z4532,Z989,Z989⟩,⟨Z1762,Z5965,Z1762,Z1762⟩,⟨(R Z2779 u38 38),Z6876,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4044 u8 8) u72 72),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1193,Z4674,Z1193,Z1193⟩,⟨Z2011,Z6194,Z2011,Z2011⟩,⟨(R u57 Z2951 57),Z7028,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z593,Z4214,Z593,Z593⟩,⟨(R u91 Z1385 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2268 108),Z6501,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3257,Z7174,Z3257,Z3257⟩⟩,⟨⟨Z776,Z4376,Z776,Z776⟩,⟨Z1531,Z5221,Z1531,Z1531⟩,⟨(R Z2565 u52 52),Z6737,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3447,Z7362,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7711 u128 128),(R u65 Z68 65)⟩,⟨(R u116 Z1031 116),Z4568,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1831,Z6022,Z1831,Z1831⟩,⟨Z2824,Z6906,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1242,Z4714,Z1242,Z1242⟩,⟨(R u121 Z2102 121),Z6249,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2998,Z7058,Z2998,Z2998⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4258,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1404 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2345 46),Z6564,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3276,(R Z7230 u24 24),Z3276,Z3276⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4420,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1549,Z5462,Z1549,Z1549⟩,⟨Z2594,Z6762,Z2594,Z2594⟩,⟨Z3525,(R Z7509 u24 24),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3980 u8 8) u72 72),(R Z7762 u128 128),(R u65 Z127 65)⟩,⟨(R u21 Z1102 21),Z4604,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u116 Z1860 116),Z6090,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2886 116),Z6948,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4757 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2168 u110 110),Z6366,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z3106 57),(R Z7108 u24 24),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4296,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1483,(R (R Z4902 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2420,Z6611,Z2420,Z2420⟩,⟨Z3327,Z7257,Z3327,Z3327⟩⟩,⟨⟨Z901,Z4458,Z901,Z901⟩,⟨(R u91 Z1586 91),Z5649,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2680 116),Z6803,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3613,Z7537,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R Z7652 u24 24),(R u65 Z24 65)⟩,⟨Z936,Z4508,Z936,Z936⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5882,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),Z6846,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4020 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1144 u85 85),Z4650,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1941 101),Z6140,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2939 121),Z6993,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4184,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1362 27),(R (R Z4809 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2256 108),(R Z6476 u24 24),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3202,Z7142,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z752 80),Z4346,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1515,Z5156,Z1515,Z1515⟩,⟨(R u121 Z2516 121),(R Z6719 u24 24),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3417,(R Z7340 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,Z7689,(R u1 Z40 1)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4540,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1773,Z5986,Z1773,Z1773⟩,⟨Z2797,(R Z6883 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4058,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1197 u85 85),Z4682,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2028,Z6202,Z2028,Z2028⟩,⟨(R u57 Z2955 57),(R Z7041 u24 24),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z602 80),Z4228,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1390 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),Z6522,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3262 u128 128),Z7180,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u80 Z809 80),Z4388,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1537,Z5418,Z1537,Z1537⟩,⟨(R u116 Z2571 116),Z6743,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3488,(R Z7369 u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R Z7731 u128 128),Z87⟩,⟨(R u116 Z1035 116),Z4578,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1848,Z6038,Z1848,Z1848⟩,⟨Z2850,Z6914,Z2850,Z2850⟩⟩,⟨⟨Z463,Z4100,Z463,Z463⟩,⟨(R Z1250 u72 72),Z4722,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2117,Z6261,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7065,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z650,Z4266,Z650,Z650⟩,⟨(R u91 Z1424 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z6571,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,⟨Z3280,(R (R Z7237 u24 24) u128 128),Z3280,Z3280⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4428,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1554 27),Z5500,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2623 116),Z6769,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3570,Z7514,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3988 u8 8) u72 72),Z7774,Z141⟩,⟨Z1112,Z4612,Z1112,Z1112⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6101,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2892 116),Z6957,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z506,Z4146,Z506,Z506⟩,⟨Z1329,(R (R Z4765 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2195 u44 44),Z6382,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7115 u24 24),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4306,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1496,Z4995,Z1496,Z1496⟩,⟨(R Z2430 u103 103),Z6621,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3337,Z7267,Z3337,Z3337⟩⟩,⟨⟨Z907,Z4466,Z907,Z907⟩,⟨(R u91 Z1596 91),Z5734,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2684 116),(R Z6820 u24 24),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3620,(R Z7545 u128 128),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7635 u24 24),(R u1 Z5 1)⟩,⟨Z920,Z4480,Z920,Z920⟩,⟨(R (R Z1631 u16 16) u24 24),Z5751,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u116 Z2690 116),(R (R Z6828 u24 24) u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3998 u8 8) u72 72),Z7794,(R Z164 u8 8)⟩,⟨Z1133,Z4622,Z1133,Z1133⟩,⟨(R u101 Z1898 101),Z6114,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 Z2904 116),(R Z6974 u24 24),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z511,Z4158,Z511,Z511⟩,⟨Z1347,(R (R Z4777 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u108 Z2203 108),(R Z6449 u24 24),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3149 121),Z7123,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z703,Z4318,Z703,Z703⟩,⟨Z1502,Z5098,Z1502,Z1502⟩,⟨(R u46 Z2437 46),(R Z6628 u128 128),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3353,Z7290,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R Z7662 u24 24),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),Z4518,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5923,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2764,Z6854,Z2764,Z2764⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4030 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1162 21),Z4660,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u39 (R u37 Z1962 37) 39),(R Z6166 u128 128),(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨(R u121 Z2944 121),Z7006,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z579,Z4194,Z579,Z579⟩,⟨(R u91 Z1378 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2261 108),(R (R Z6489 u24 24) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3209 u110 110),Z7150,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u80 Z758 80),Z4358,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1524,Z5187,Z1524,Z1524⟩,⟨Z2547,Z6726,Z2547,Z2547⟩,⟨Z3434,Z7345,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,Z7697,(R u1 Z45 1)⟩,⟨(R u116 Z1022 116),Z4550,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1814 u103 103),Z5997,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2803,Z6893,Z2803,Z2803⟩⟩,⟨⟨(R u1 Z411 1),Z4072,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1229,Z4696,Z1229,Z1229⟩,⟨(R (R Z2061 u72 72) u103 103),Z6225,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨(R u121 Z2976 121),Z7048,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4240,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1397 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z6538,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3269,Z7205,Z3269,Z3269⟩⟩,⟨⟨(R u80 Z819 80),Z4406,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1542,Z5437,Z1542,Z1542⟩,⟨(R u116 Z2580 116),(R Z6752 u24 24),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3509,Z7390,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,Z7739,(R u1 Z101 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z4588,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u108 Z1853 108),Z6062,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2858 u103 103),Z6922,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4732,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),Z6285,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3052,Z7086,Z3052,Z3052⟩⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨(R u91 Z1429 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,Z6593,Z2389,Z2389⟩,⟨Z3285,Z7246,Z3285,Z3285⟩⟩,⟨⟨Z883,Z4442,Z883,Z883⟩,⟨(R u27 Z1565 27),Z5592,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2646,(R Z6778 u128 128),Z2646,Z2646⟩,⟨Z3578,Z7523,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R (R Z7642 u24 24) u128 128),(R u1 Z15 1)⟩,⟨Z929,Z4492,Z929,Z929⟩,⟨Z1643,Z5772,Z1643,Z1643⟩,⟨(R u116 Z2694 116),Z6834,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4006 u8 8) u72 72),Z7810,(R Z189 u72 72)⟩,⟨Z1137,Z4634,Z1137,Z1137⟩,⟨(R u101 Z1903 101),Z6125,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2927 57),(R (R Z6981 u24 24) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4166,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1352,(R (R Z4800 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2222,(R Z6456 u24 24),Z2222,Z2222⟩,⟨(R u46 Z3166 46),Z7128,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z714,Z4328,Z714,Z714⟩,⟨Z1507,Z5141,Z1507,Z1507⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6686 u128 128),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3375,Z7315,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R Z7679 u24 24),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z4526,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1759,Z5958,Z1759,Z1759⟩,⟨(R (R Z2776 u38 38) u53 53),Z6861,(R (R Z2776 u38 38) u53 53),(R (R Z2776 u38 38) u53 53)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4038 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1182,Z4668,Z1182,Z1182⟩,⟨(R u39 (R u37 Z1972 37) 39),Z6178,(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u57 Z2948 57),Z7013,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4206,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1382 91),(R (R Z4831 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2265 108),Z6494,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3221,(R Z7166 u128 128),Z3221,Z3221⟩⟩,⟨⟨Z765,Z4366,Z765,Z765⟩,⟨Z1528,Z5210,Z1528,Z1528⟩,⟨Z2561,Z6732,Z2561,Z2561⟩,⟨Z3441,Z7354,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7707,(R u65 Z65 65)⟩,⟨(R u116 Z1028 116),Z4560,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1819,Z6010,Z1819,Z1819⟩,⟨Z2811,Z6901,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1236,Z4708,Z1236,Z1236⟩,⟨(R (R Z2086 u33 33) u45 45),(R Z6245 u24 24),(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,⟨(R u121 Z2980 121),Z7054,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z4252,Z621,Z621⟩,⟨(R u27 Z1401 27),(R (R Z4864 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2325 u110 110),Z6558,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3273,(R Z7227 u24 24),Z3273,Z3273⟩⟩,⟨⟨(R u80 Z826 80),Z4414,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1546,Z5444,Z1546,Z1546⟩,⟨Z2586,Z6756,Z2586,Z2586⟩,⟨Z3521,(R Z7503 u24 24),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3974 u8 8) u72 72),Z7746,(R u65 Z118 65)⟩,⟨Z1095,Z4598,Z1095,Z1095⟩,⟨Z1857,Z6070,Z1857,Z1857⟩,⟨Z2867,Z6930,Z2867,Z2867⟩⟩,⟨⟨Z485,Z4120,Z485,Z485⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4753 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2158 108),Z6358,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u116 Z3093 116),Z7093,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u46 Z678 46),Z4290,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u21 Z1456 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2411,(R Z6600 u128 128),Z2411,Z2411⟩,⟨Z3323,Z7252,Z3323,Z3323⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R u91 Z1580 91),Z5615,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2677 116),Z6797,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3598,Z7531,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7649 u24 24),(R u65 Z21 65)⟩,⟨Z933,Z4502,Z933,Z933⟩,⟨(R Z1654 u128 128),Z5849,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2698 116),Z6840,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4014 u8 8) u72 72),(R Z7817 u128 128),(R Z193 u72 72)⟩,⟨Z1141,Z4644,Z1141,Z1141⟩,⟨(R u101 Z1935 101),Z6136,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2933 121),Z6987,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4178,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1356,(R (R Z4806 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2253 108),(R Z6462 u24 24),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u46 Z3174 46),(R Z7136 u128 128),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R Z747 u16 16),Z4340,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1511,Z5150,Z1511,Z1511⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6713,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3382,(R Z7334 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R (R Z7686 u24 24) u128 128),(R u1 Z37 1)⟩,⟨Z1003,Z4534,Z1003,Z1003⟩,⟨Z1763,Z5966,Z1763,Z1763⟩,⟨Z2790,(R Z6877 u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4046 u8 8) u72 72),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1194,Z4676,Z1194,Z1194⟩,⟨(R u39 Z2016 39),Z6197,(R u39 Z2016 39),(R u39 Z2016 39)⟩,⟨(R u57 Z2952 57),Z7029,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4218,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1387 91),(R (R Z4839 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2269 108),Z6502,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3258 u128 128),Z7177,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z804 80),Z4378,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1533,Z5366,Z1533,Z1533⟩,⟨(R Z2567 u52 52),Z6738,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3449,Z7365,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7724,(R u65 Z69 65)⟩,⟨Z1032,Z4572,Z1032,Z1032⟩,⟨Z1845,(R Z6026 u128 128),Z1845,Z1845⟩,⟨Z2837,Z6907,Z2837,Z2837⟩⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,⟨Z1245,Z4716,Z1245,Z1245⟩,⟨(R u121 Z2106 121),Z6255,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7059,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4260,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1421 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2348 46),(R Z6566 u128 128),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3277,(R Z7233 u24 24),Z3277,Z3277⟩⟩,⟨⟨Z830,Z4422,Z830,Z830⟩,⟨Z1550,Z5469,Z1550,Z1550⟩,⟨(R Z2616 u52 52),Z6765,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3564,(R Z7510 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3982 u8 8) u72 72),Z7766,(R u65 Z129 65)⟩,⟨(R u21 Z1103 21),Z4606,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6093,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2888,Z6949,Z2888,Z2888⟩⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,⟨Z1307,(R (R Z4758 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2170,Z6369,Z2170,Z2170⟩,⟨(R u57 Z3112 57),(R Z7109 u24 24),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z688,Z4298,Z688,Z688⟩,⟨Z1489,Z4922,Z1489,Z1489⟩,⟨Z2424,Z6612,Z2424,Z2424⟩,⟨Z3331,Z7260,Z3331,Z3331⟩⟩,⟨⟨Z904,Z4460,Z904,Z904⟩,⟨(R u91 Z1590 91),Z5656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2681 116),Z6804,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3614,Z7541,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R Z7655 u24 24),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z4510,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5890,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),(R Z6847 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,(R (R Z4022 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1145 u85 85),Z4652,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1957 u110 110),Z6150,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u121 Z2940 121),Z6998,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4186,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1364 27),(R (R Z4810 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2257 108),(R Z6482 u24 24),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7143,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u80 Z753 80),Z4348,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1516,Z5163,Z1516,Z1516⟩,⟨(R u121 Z2529 121),Z6720,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3418,(R Z7341 u24 24),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,Z7692,(R u1 Z41 1)⟩,⟨Z1016,Z4542,Z1016,Z1016⟩,⟨(R Z1789 u33 33),Z5990,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2799,Z6884,Z2799,Z2799⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4060,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1198 u85 85),Z4684,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6204,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2956 57),Z7042,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4230,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1391 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2273 108),Z6525,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3265,Z7185,Z3265,Z3265⟩⟩,⟨⟨(R u80 Z810 80),Z4394,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1538,Z5428,Z1538,Z1538⟩,⟨Z2574,Z6745,Z2574,Z2574⟩,⟨Z3491,Z7372,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R Z7732 u128 128),Z88⟩,⟨Z1036,Z4580,Z1036,Z1036⟩,⟨(R u108 Z1849 108),Z6040,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2853 u103 103),Z6915,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,⟨(R Z1251 u72 72),Z4724,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u46 Z2122 46),Z6262,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7066,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4270,Z665,Z665⟩,⟨(R u91 Z1425 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z6572,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,⟨Z3281,Z7238,Z3281,Z3281⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4432,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1558 27),Z5503,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2626 116),Z6770,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3572,Z7517,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z149,(R (R Z3990 u8 8) u72 72),(R Z7775 u128 128),Z149⟩,⟨Z1113,Z4614,Z1113,Z1113⟩,⟨(R u101 Z1890 101),Z6102,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2895,(R Z6958 u128 128),Z2895,Z2895⟩⟩,⟨⟨Z507,Z4150,Z507,Z507⟩,⟨Z1330,(R (R Z4766 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u108 Z2197 108),Z6384,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),(R Z7116 u24 24),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4308,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R Z1498 u85 85),Z5071,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2432 u103 103),Z6622,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3339,Z7269,Z3339,Z3339⟩⟩,⟨⟨Z908,Z4468,Z908,Z908⟩,⟨(R u91 Z1597 91),Z5735,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2685 116),(R Z6821 u24 24),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3632,Z7559,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R Z7638 u24 24),(R u1 Z6 1)⟩,⟨Z924,Z4484,Z924,Z924⟩,⟨(R (R Z1632 u16 16) u24 24),Z5754,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u116 Z2691 116),Z6829,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z4000 u8 8) u72 72),(R Z7795 u128 128),(R Z166 u8 8)⟩,⟨Z1134,Z4624,Z1134,Z1134⟩,⟨(R u101 Z1899 101),Z6116,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2909 u128 128),(R Z6977 u24 24),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,⟨Z1348,(R (R Z4782 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u108 Z2205 108),(R Z6450 u24 24),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3150 121),Z7125,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4320,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1504,Z5100,Z1504,Z1504⟩,⟨(R u46 Z2438 46),Z6678,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3359,(R Z7292 u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R Z7664 u24 24),(R u65 Z30 65)⟩,⟨(R u91 Z973 91),Z4520,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1737 u33 33) u38 38),Z5946,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2766,(R Z6855 u128 128),Z2766,Z2766⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4032 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1164 21),Z4662,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u39 (R u37 Z1969 37) 39),(R Z6168 u128 128),(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨(R u121 Z2945 121),Z7007,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4196,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1379 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),(R (R Z6490 u24 24) u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7151 u128 128),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4360,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1525,Z5188,Z1525,Z1525⟩,⟨Z2551,Z6729,Z2551,Z2551⟩,⟨Z3436,Z7348,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,Z7700,(R u65 Z62 65)⟩,⟨(R u116 Z1025 116),Z4552,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1815,Z5998,Z1815,Z1815⟩,⟨Z2804,Z6896,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z417 1),Z4078,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1231,Z4700,Z1231,Z1231⟩,⟨(R (R Z2062 u72 72) u103 103),Z6226,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u121 Z2977 121),Z7050,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4242,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1398 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),Z6540,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3270,Z7207,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z822 80),Z4408,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1543,Z5440,Z1543,Z1543⟩,⟨(R u116 Z2581 116),Z6753,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3512,Z7395,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R Z7740 u128 128),(R u65 Z115 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4590,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u116 Z1854 116),Z6064,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2859,Z6923,Z2859,Z2859⟩⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4733 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),Z6286,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3074 u52 52),Z7087,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z671,Z4284,Z671,Z671⟩,⟨Z1446,(R (R Z4888 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u39 Z2391 39),Z6594,(R u39 Z2391 39),(R u39 Z2391 39)⟩,⟨Z3317,(R Z7247 u128 128),Z3317,Z3317⟩⟩,⟨⟨Z885,Z4444,Z885,Z885⟩,⟨(R u27 Z1570 27),Z5596,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2674 116),(R Z6794 u24 24),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3579,Z7526,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3690,(R Z7643 u24 24),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z930,Z4496,Z930,Z930⟩,⟨(R u80 Z1644 80),Z5773,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2695 116),Z6837,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4008 u8 8) u72 72),(R Z7811 u128 128),(R Z190 u72 72)⟩,⟨Z1138,Z4636,Z1138,Z1138⟩,⟨(R (R u101 Z1904 101) u103 103),Z6126,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2929 57),Z6982,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4168,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1353,(R (R Z4801 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u108 Z2250 108),(R Z6457 u24 24),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u46 Z3170 46),Z7129,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨(R Z722 u110 110),Z4332,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1508,Z5144,Z1508,Z1508⟩,⟨(R u108 Z2466 108),Z6701,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3376,Z7318,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7680 u24 24),(R u65 Z34 65)⟩,⟨(R u91 Z982 91),Z4528,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1760,Z5961,Z1760,Z1760⟩,⟨(R (R Z2777 u38 38) u53 53),(R Z6862 u128 128),(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩⟩,⟨⟨Z298,(R (R Z4040 u8 8) u72 72),Z298,Z298⟩,⟨Z1183,Z4670,Z1183,Z1183⟩,⟨(R u39 (R u37 Z1973 37) 39),(R Z6185 u24 24),(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨(R u57 Z2949 57),Z7014,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4210,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1383 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2266 108),Z6497,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3251,Z7170,Z3251,Z3251⟩⟩,⟨⟨Z766,Z4368,Z766,Z766⟩,⟨Z1529,Z5216,Z1529,Z1529⟩,⟨(R Z2562 u52 52),Z6734,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3445,Z7357,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,Z7709,(R u65 Z66 65)⟩,⟨Z1029,Z4562,Z1029,Z1029⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨Z2813,Z6903,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1238,Z4710,Z1238,Z1238⟩,⟨(R u121 Z2093 121),(R Z6246 u24 24),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2981 121),(R Z7056 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4254,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1402 27),(R (R Z4865 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2341 46),Z6561,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3274,(R Z7228 u24 24),Z3274,Z3274⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4416,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1547,Z5452,Z1547,Z1547⟩,⟨Z2587,Z6759,Z2587,Z2587⟩,⟨Z3522,(R Z7504 u24 24),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3976 u8 8) u72 72),(R Z7747 u128 128),(R u65 Z125 65)⟩,⟨(R u21 Z1100 21),Z4600,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6072,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2873,(R Z6931 u128 128),Z2873,Z2873⟩⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4755 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2159 108),Z6362,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7094 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z679,Z4292,Z679,Z679⟩,⟨Z1470,(R (R Z4900 u8 8) u72 72),Z1470,Z1470⟩,⟨Z2414,Z6609,Z2414,Z2414⟩,⟨Z3325,Z7254,Z3325,Z3325⟩⟩,⟨⟨Z896,Z4454,Z896,Z896⟩,⟨(R u91 Z1584 91),Z5636,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2678 116),Z6798,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3602,Z7534,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z7650 u24 24),(R u65 Z22 65)⟩,⟨Z934,Z4504,Z934,Z934⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5851,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2699 116),Z6843,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4016 u8 8) u72 72),Z7846,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1142 u85 85),Z4646,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1937 101),Z6137,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2934 121),(R Z6991 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4180,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1357,(R (R Z4807 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u108 Z2254 108),(R Z6464 u24 24),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u46 Z3178 46),Z7137,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z749 u16 16),Z4342,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1512,Z5153,Z1512,Z1512⟩,⟨Z2488,Z6714,Z2488,Z2488⟩,⟨Z3412,(R Z7335 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R (R Z7687 u24 24) u128 128),(R u1 Z38 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4536,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨Z2792,Z6881,Z2792,Z2792⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4048 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1195 u85 85),Z4678,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u39 Z2017 39),Z6198,(R u39 Z2017 39),(R u39 Z2017 39)⟩,⟨(R u57 Z2953 57),Z7037,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4220,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1388 91),(R (R Z4840 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2270 108),Z6504,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3259 u128 128),Z7178,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),Z4380,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1535,Z5399,Z1535,Z1535⟩,⟨(R u116 Z2568 116),Z6739,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3465,Z7367,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7725,(R u65 Z70 65)⟩,⟨(R u116 Z1033 116),Z4574,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1846 108),Z6030,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2839,Z6908,Z2839,Z2839⟩⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,⟨(R Z1248 u72 72),Z4718,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2109 121),Z6257,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7060,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z645,Z4262,Z645,Z645⟩,⟨(R u91 Z1422 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z6569,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,⟨Z3278,(R Z7235 u24 24),Z3278,Z3278⟩⟩,⟨⟨(R u1 Z833 1),Z4424,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1552,Z5472,Z1552,Z1552⟩,⟨(R Z2618 u52 52),(R Z6767 u24 24),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3568,(R (R Z7511 u24 24) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3984 u8 8) u72 72),Z7771,(R u65 Z130 65)⟩,⟨(R u21 Z1104 21),Z4608,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1862 108),Z6094,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2889,Z6950,Z2889,Z2889⟩⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,⟨Z1318,(R (R Z4761 u8 8) u72 72),Z1318,Z1318⟩,⟨(R Z2193 u44 44),Z6370,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3132 121),(R Z7110 u24 24),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 Z689 46),Z4300,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R Z1494 u85 85),Z4953,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2427,Z6618,Z2427,Z2427⟩,⟨Z3333,Z7262,Z3333,Z3333⟩⟩,⟨⟨Z905,Z4462,Z905,Z905⟩,⟨(R u91 Z1591 91),Z5691,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2682 116),(R Z6818 u24 24),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3615,Z7543,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R Z7657 u24 24),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4512,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,Z5898,Z1712,Z1712⟩,⟨(R u101 Z2738 101),Z6848,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4024 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1146 u85 85),Z4654,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u39 (R u37 Z1959 37) 39),Z6158,(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u121 Z2941 121),Z6999,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,Z4188,Z560,Z560⟩,⟨(R u27 Z1365 27),(R (R Z4811 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),(R Z6484 u24 24),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3206 u128 128),(R Z7144 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z754 80),Z4352,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1518,Z5174,Z1518,Z1518⟩,⟨(R u121 Z2532 121),Z6721,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3420,(R (R Z7342 u24 24) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,Z7694,(R u1 Z42 1)⟩,⟨Z1018,Z4544,Z1018,Z1018⟩,⟨Z1799,Z5993,Z1799,Z1799⟩,⟨Z2800,Z6887,Z2800,Z2800⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4064,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1199,Z4688,Z1199,Z1199⟩,⟨(R Z2058 u103 103),Z6214,(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R u121 Z2973 121),Z7043,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4232,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1393 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z6526,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3266,Z7186,Z3266,Z3266⟩⟩,⟨⟨(R u80 Z813 80),Z4396,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1539,Z5430,Z1539,Z1539⟩,⟨Z2577,Z6746,Z2577,Z2577⟩,⟨Z3495,Z7374,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,Z7733,(R u1 Z89 1)⟩,⟨(R u21 Z1044 21),Z4582,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 Z1850 116),Z6046,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2855 u103 103),(R Z6916 u128 128),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z472,Z4106,Z472,Z472⟩,⟨(R Z1252 u72 72),Z4726,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u46 Z2134 46),Z6264,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7067 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4272,Z666,Z666⟩,⟨(R u91 Z1426 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6582,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3282,Z7239,Z3282,Z3282⟩⟩,⟨⟨(R u65 Z859 65),Z4434,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z5505,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2627 116),Z6771,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3574,Z7519,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3992 u8 8) u72 72),Z7788,Z161⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨(R u101 Z1891 101),Z6105,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2897 116),(R Z6971 u24 24),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z508,Z4152,Z508,Z508⟩,⟨Z1331,(R (R Z4767 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u108 Z2198 108),Z6390,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3142 121),(R (R Z7117 u24 24) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4310,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1499 u85 85),Z5089,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2433 u103 103),Z6623,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3341,Z7270,Z3341,Z3341⟩⟩,⟨⟨Z909,Z4470,Z909,Z909⟩,⟨(R u91 Z1598 91),Z5736,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2686 116),(R Z6824 u24 24),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3633,Z7564,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z7640 u24 24),(R u1 Z9 1)⟩,⟨Z926,Z4486,Z926,Z926⟩,⟨(R u80 Z1635 80),Z5759,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2692 116),Z6830,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4002 u8 8) u72 72),(R Z7796 u128 128),(R Z167 u8 8)⟩,⟨Z1135,Z4626,Z1135,Z1135⟩,⟨(R u101 Z1901 101),(R Z6121 u24 24),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2917 57),(R Z6979 u24 24),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4162,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1350,(R (R Z4783 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2209,(R Z6452 u24 24),Z2209,Z2209⟩,⟨Z3155,Z7126,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z709 80),Z4324,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1505,Z5136,Z1505,Z1505⟩,⟨Z2443,Z6681,Z2443,Z2443⟩,⟨Z3372,Z7309,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R Z7665 u24 24),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z4522,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1755,Z5954,Z1755,Z1755⟩,⟨Z2771,Z6858,Z2771,Z2771⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4034 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1180,Z4664,Z1180,Z1180⟩,⟨(R u39 (R u37 Z1970 37) 39),Z6170,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨Z2946,(R Z7008 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4198,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1380 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2263 108),(R (R Z6491 u24 24) u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3211,Z7164,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z760 80),Z4362,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1526,Z5208,Z1526,Z1526⟩,⟨Z2558,(R Z6730 u128 128),Z2558,Z2558⟩,⟨Z3437,Z7351,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7703,(R u65 Z63 65)⟩,⟨Z1026,Z4554,Z1026,Z1026⟩,⟨(R Z1817 u103 103),Z6000,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2805,Z6899,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1232,Z4704,Z1232,Z1232⟩,⟨Z2064,Z6228,Z2064,Z2064⟩,⟨(R u121 Z2978 121),Z7051,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4244,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1399 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),Z6550,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3271,Z7210,Z3271,Z3271⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4410,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1544,Z5441,Z1544,Z1544⟩,⟨(R u116 Z2582 116),Z6754,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3515,(R Z7501 u24 24),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,Z7743,(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4592,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u108 Z1855 108),Z6066,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2861,Z6924,Z2861,Z2861⟩⟩,⟨⟨Z482,Z4116,Z482,Z482⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4736 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2152,(R Z6354 u24 24),Z2152,Z2152⟩,⟨(R (R Z3076 u44 44) u52 52),Z7090,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z676,Z4286,Z676,Z676⟩,⟨Z1447,(R (R Z4892 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2392,Z6596,Z2392,Z2392⟩,⟨Z3321,Z7248,Z3321,Z3321⟩⟩,⟨⟨Z887,Z4446,Z887,Z887⟩,⟨(R u27 Z1571 27),Z5601,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2675 116),Z6795,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3593,Z7528,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7644 u24 24),(R u65 Z19 65)⟩,⟨Z931,Z4498,Z931,Z931⟩,⟨(R u80 Z1646 80),Z5829,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2696 116),(R Z6838 u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z191,(R (R Z4010 u8 8) u72 72),Z7815,Z191⟩,⟨Z1139,Z4638,Z1139,Z1139⟩,⟨(R u101 Z1932 101),Z6130,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2930 121),Z6983,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4174,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1354,(R (R Z4802 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u108 Z2251 108),(R Z6458 u24 24),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u46 Z3172 46),Z7132,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z724,Z4334,Z724,Z724⟩,⟨Z1509,Z5145,Z1509,Z1509⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6702,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3378,(R Z7332 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R (R Z7681 u24 24) u128 128),Z35⟩,⟨Z985,Z4530,Z985,Z985⟩,⟨Z1761,Z5962,Z1761,Z1761⟩,⟨(R (R Z2778 u38 38) u53 53),Z6875,(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩⟩,⟨⟨Z300,(R (R Z4042 u8 8) u72 72),Z300,Z300⟩,⟨Z1184,Z4672,Z1184,Z1184⟩,⟨(R u39 (R u37 Z1974 37) 39),(R Z6186 u24 24),(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨(R u57 Z2950 57),(R Z7015 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4212,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1384 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2267 108),Z6498,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3252,(R Z7172 u128 128),Z3252,Z3252⟩⟩,⟨⟨Z768,Z4370,Z768,Z768⟩,⟨Z1530,Z5217,Z1530,Z1530⟩,⟨(R Z2563 u52 52),(R Z6736 u24 24),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3446,Z7360,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,Z7710,(R u65 Z67 65)⟩,⟨(R u116 Z1030 116),Z4564,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1825,Z6021,Z1825,Z1825⟩,⟨Z2815,(R Z6905 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1240,Z4712,Z1240,Z1240⟩,⟨(R u121 Z2100 121),(R Z6248 u24 24),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),Z7057,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4256,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1403 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2342 46),Z6562,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3275,(R Z7229 u24 24),Z3275,Z3275⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4418,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1548,Z5454,Z1548,Z1548⟩,⟨Z2592,Z6761,Z2592,Z2592⟩,⟨Z3524,(R Z7507 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3978 u8 8) u72 72),Z7761,(R u65 Z126 65)⟩,⟨(R u21 Z1101 21),Z4602,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 Z1859 108),Z6082,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6947 u24 24),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z492,Z4126,Z492,Z492⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4756 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2163,Z6364,Z2163,Z2163⟩,⟨Z3105,(R Z7107 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R u46 Z680 46),Z4294,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1476,(R (R Z4901 u8 8) u72 72),Z1476,Z1476⟩,⟨Z2418,Z6610,Z2418,Z2418⟩,⟨Z3326,Z7255,Z3326,Z3326⟩⟩,⟨⟨Z898,Z4456,Z898,Z898⟩,⟨(R u91 Z1585 91),Z5641,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2679 116),Z6801,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3603,Z7536,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R (R Z7651 u24 24) u128 128),(R u65 Z23 65)⟩,⟨Z935,Z4506,Z935,Z935⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5871,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2729 101),Z6845,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4018 u8 8) u72 72),(R Z7848 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1143 u85 85),Z4648,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1938 101),Z6138,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2935 121),Z6992,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4182,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1358,(R (R Z4808 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u108 Z2255 108),(R Z6474 u24 24),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3193,Z7140,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z751 80),Z4344,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1513,Z5155,Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z6717,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3415,(R Z7338 u24 24),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,Z7688,(R u1 Z39 1)⟩,⟨(R Z1013 u52 52),Z4538,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u39 Z1770 39),(R Z5982 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2794,(R Z6882 u128 128),Z2794,Z2794⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4052,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),Z4680,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u39 Z2019 39),Z6201,(R u39 Z2019 39),(R u39 Z2019 39)⟩,⟨(R u57 Z2954 57),Z7039,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4222,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1389 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2271 108),Z6514,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3260 u128 128),Z7179,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4384,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1536,Z5402,Z1536,Z1536⟩,⟨(R u116 Z2570 116),Z6740,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3467,Z7368,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7726 u128 128),(R u65 Z71 65)⟩,⟨(R u116 Z1034 116),Z4576,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z6034,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2841,Z6909,Z2841,Z2841⟩⟩,⟨⟨Z462,Z4098,Z462,Z462⟩,⟨Z1249,Z4720,Z1249,Z1249⟩,⟨Z2112,Z6258,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7063,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z648,Z4264,Z648,Z648⟩,⟨(R u91 Z1423 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z6570,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,⟨Z3279,(R Z7236 u24 24),Z3279,Z3279⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4426,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨(R u116 Z2621 116),Z6768,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3569,Z7512,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3986 u8 8) u72 72),Z7773,Z139⟩,⟨(R u21 Z1105 21),Z4610,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u116 Z1863 116),(R Z6098 u128 128),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2891 116),Z6951,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z504,Z4144,Z504,Z504⟩,⟨Z1324,(R (R Z4764 u8 8) u72 72),Z1324,Z1324⟩,⟨(R Z2194 u44 44),Z6372,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3136 121),(R Z7113 u24 24),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4304,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R Z1495 u85 85),Z4956,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2429 u103 103),Z6620,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3335,Z7263,Z3335,Z3335⟩⟩,⟨⟨Z906,Z4464,Z906,Z906⟩,⟨(R u91 Z1592 91),Z5710,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2683 116),(R Z6819 u24 24),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3616,Z7544,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R Z7658 u24 24),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),Z4514,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,(R Z5906 u24 24),Z1726,Z1726⟩,⟨(R u101 Z2740 101),Z6851,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4026 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1148,Z4656,Z1148,Z1148⟩,⟨(R u39 (R u37 Z1960 37) 39),Z6161,(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u121 Z2942 121),Z7001,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,Z4190,Z565,Z565⟩,⟨(R u27 Z1368 27),(R (R Z4819 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2259 108),(R Z6485 u24 24),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7147,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4354,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1519,Z5175,Z1519,Z1519⟩,⟨Z2537,Z6722,Z2537,Z2537⟩,⟨Z3432,Z7343,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,Z7695,(R u1 Z43 1)⟩,⟨(R u116 Z1019 116),Z4546,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1812 u103 103),Z5994,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2801,(R Z6889 u24 24),Z2801,Z2801⟩⟩,⟨⟨(R Z352 u103 103),Z4066,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1200 u85 85),Z4690,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2059 u72 72) u103 103),Z6222,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u121 Z2974 121),Z7044,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z605,Z4234,Z605,Z605⟩,⟨(R u27 Z1395 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),Z6534,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3267,(R Z7187 u128 128),Z3267,Z3267⟩⟩,⟨⟨(R u80 Z815 80),Z4400,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1540,Z5431,Z1540,Z1540⟩,⟨(R u116 Z2578 116),(R Z6747 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3496,Z7375,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,Z7736,(R u1 Z90 1)⟩,⟨(R u21 Z1047 21),Z4584,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1851,(R Z6054 u24 24),Z1851,Z1851⟩,⟨(R Z2856 u103 103),(R Z6920 u24 24),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z475,Z4108,Z475,Z475⟩,⟨(R Z1253 u72 72),Z4728,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u46 Z2135 46),Z6274,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7083 u24 24),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4276,Z668,Z668⟩,⟨(R u91 Z1427 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,Z6589,Z2382,Z2382⟩,⟨Z3283,Z7240,Z3283,Z3283⟩⟩,⟨⟨(R u65 Z866 65),Z4436,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z5549,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2630 116),Z6776,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3575,(R Z7521 u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3994 u8 8) u72 72),Z7789,(R Z162 u8 8)⟩,⟨Z1115,Z4618,Z1115,Z1115⟩,⟨(R u101 Z1892 101),Z6106,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2898 116),(R Z6972 u24 24),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z509,Z4154,Z509,Z509⟩,⟨Z1344,(R (R Z4770 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2200 108),Z6393,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z3143 121),Z7119,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4312,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1500,Z5090,Z1500,Z1500⟩,⟨(R Z2434 u103 103),Z6624,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3351,(R Z7271 u128 128),Z3351,Z3351⟩⟩,⟨⟨Z914,Z4472,Z914,Z914⟩,⟨Z1606,Z5737,Z1606,Z1606⟩,⟨(R u116 Z2687 116),(R Z6826 u24 24),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3635,(R Z7633 u24 24),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34170 ok34170)
