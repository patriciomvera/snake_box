import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s16944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8707601870102859120652) (lf 57349) (lf 57349)) (lf 483379) (lf 17248821471) (lf 3547567)) (node (node (lf 1543675923) (lf 90169885884436) (lf 1543675923) (lf 1543675923)) (lf 1135012671697354924) (lf 69826438324271) (lf 3539327)) (node (node (lf 1946378261) (lf 8707863086577828479002) (lf 1946378261) (lf 1946378261)) (lf 1941709) (lf 17249018041) (lf 1080989266169593896)) (node (node (lf 125905692598437) (lf 990900775847329862) (lf 125905692598437) (lf 125905692598437)) (lf 16711950551) (lf 141304358904001) (lf 12013830180))) (node (node (node (lf 1335435) (lf 8781541968785162420236) (lf 1335435) (lf 1335435)) (lf 516153) (lf 15369789605) (lf 3408215)) (node (node (lf 83418980840616371454885892) (lf 7305703368091958116372) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226783) (lf 132507192107185) (lf 1008898684836642856)) (node (node (lf 14832345237) (lf 999889283538616356) (lf 14832345237) (lf 14832345237)) (lf 14966972615) (lf 9372081034554964132026) (lf 1080987068756918336)) (node (node (lf 3288670245) (lf 8781650099156684619868) (lf 3288670245) (lf 3288670245)) (lf 14832853147) (lf 3195149) (lf 135801497845808))) (node (node (node (lf 10134610055) (lf 7305577264003856629774) (lf 10134610055) (lf 10134610055)) (lf 8120639541) (lf 8121016393) (lf 3228009)) (node (node (lf 14429659287) (lf 8707854076080038838292) (lf 14429659287) (lf 14429659287)) (lf 1736908) (lf 2056403) (lf 1144019867797536832)) (node (node (lf 122606218043535) (lf 140749300564016) (lf 122606218043535) (lf 122606218043535)) (lf 14698586323) (lf 115457138711704186634747998) (lf 1112467182681440268)) (node (lf 130304007577765) (lf 9298167940976811344076) (lf 3408153) (lf 130849266335795))) (node (node (node (lf 1206988891270258698) (lf 7305703364793423233038) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1414197357163462682) (lf 16846266603) (lf 3539315)) (node (node (lf 12416393365) (lf 140747824168986) (lf 12416393365) (lf 12416393365)) (lf 745551) (lf 16980549845) (lf 138554572365948)) (node (node (lf 1297089473536049180) (lf 130856782774366) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 1745045) (lf 70927023808609) (lf 999897533097164814)) (node (lf 131403384938639) (lf 9371954918371161194654) (lf 3440943) (lf 81373255860236)))) (node (node (node (node (lf 548869) (lf 120955675049996) (lf 548869) (lf 548869)) (lf 1532083) (lf 6913040483) (lf 3490121)) (node (node (lf 10403094675) (lf 8117306064141126238228) (lf 10403094675) (lf 10403094675)) (lf 1135012671294636188) (lf 13503584176538181550126) (lf 85771235688476)) (node (node (lf 51129237069845) (lf 11006509092) (lf 51129237069845) (lf 51129237069845)) (lf 15906480269) (lf 8389615675) (lf 1035922479140896812)) (node (node (lf 1026919682362613922) (lf 8191345269503022563398) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 16711950489) (lf 141304224686305) (lf 13289021510))) (node (node (node (lf 2483134469) (lf 1071933684510752780) (lf 2483134469) (lf 2483134469)) (lf 1515687) (lf 1099008066820260004) (lf 3195229)) (node (node (lf 810733705035423890) (lf 8707655917696434176020) (lf 810733705035423890) (lf 810733705035423890)) (lf 1581121) (lf 1153054011731837104) (lf 1116985075893731368)) (node (node (lf 2080595983) (lf 8191345250811324891172) (lf 2080595983) (lf 2080595983)) (lf 14966972559) (lf 68727329366109) (lf 1144037459110920264)) (node (lf 11342766245) (lf 14698569883) (lf 3326221) (lf 108863664291910))) (node (node (node (lf 1253511) (lf 7305604285601620901902) (lf 1253511) (lf 1253511)) (lf 12953526453) (lf 8120999977) (lf 3178861)) (node (node (lf 14429708439) (lf 90170288537626) (lf 14429708439) (lf 14429708439)) (lf 1630279) (lf 2007157) (lf 1117010364661170262)) (node (node (lf 999903581552459926) (lf 129755660517446) (lf 999903581552459926) (lf 999903581552459926)) (lf 14698569875) (lf 141304358887647) (lf 12013633548)) (node (lf 15906218149) (lf 69825364451415) (lf 3293467) (lf 999920075568562268))) (node (node (node (lf 1171471) (lf 8707754993589701623822) (lf 1171471) (lf 1171471)) (lf 1126004372998078618) (lf 68726792478765) (lf 3424633)) (node (node (lf 85232590957989897477251082) (lf 8191147086930162090010) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12175328519692063621130) (lf 991351) (lf 131951596470296)) (node (node (lf 11208532131) (lf 8191246178216592326704) (lf 11208532131) (lf 11208532131)) (lf 52232641372183) (lf 70926889590849) (lf 16577101844)) (node (lf 1071961176731410574) (lf 1843297) (lf 3309873) (lf 8707529812508821061644)))) (node (node (node (node (lf 548871) (lf 140746884644876) (lf 548871) (lf 548871)) (lf 64324987297813) (lf 15369789603) (lf 3178833)) (node (node (lf 14161240211) (lf 96766955749396) (lf 14161240211) (lf 14161240211)) (lf 4228341791) (lf 140203773452463) (lf 774706006654812190)) (node (node (lf 6241361933) (lf 130852890460196) (lf 6241361933) (lf 6241361933)) (lf 7449747535) (lf 17114833147) (lf 1144046258291195948)) (node (node (lf 6912598055) (lf 8781650087062056714310) (lf 6912598055) (lf 6912598055)) (lf 136354475983000) (lf 9482770506747171569856) (lf 974928))) (node (node (node (lf 2617368583) (lf 8707863078881247084556) (lf 2617368583) (lf 2617368583)) (lf 1466519) (lf 6912794663) (lf 3162463)) (node (node (lf 954862087519273109) (lf 8707754996888236507156) (lf 954862087519273109) (lf 954862087519273109)) (lf 12953575601) (lf 679987) (lf 1116991672963498036)) (node (node (lf 6375596055) (lf 8781650068370359042084) (lf 6375596055) (lf 6375596055)) (lf 1513262256791076936) (lf 17249050869) (lf 136355548954696)) (node (lf 12416589993) (lf 68725987057693) (lf 3260687) (lf 999907980940656710))) (node (node (node (lf 122891) (lf 8191093037137563779086) (lf 122891) (lf 122891)) (lf 12953526441) (lf 1621351947657871400) (lf 3309933)) (node (node (lf 1677910037) (lf 8707601877799440515098) (lf 1677910037) (lf 1677910037)) (lf 98531217821735768159698950) (lf 8389566549) (lf 131956428505155)) (node (node (lf 4362330141) (lf 15838576720) (lf 4362330141) (lf 4362330141)) (lf 64327672045589) (lf 9445881521099734106334) (lf 135799081926668)) (node (lf 1433647) (lf 105785658228184424664186910) (lf 3277089) (lf 5682236762817187397644))) (node (node (node (lf 9961593105864873598986) (lf 8781641049076476379150) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12550774941) (lf 1639378441399468076) (lf 3219847)) (node (node (lf 120407194837147) (lf 8781541976481743814682) (lf 120407194837147) (lf 120407194837147)) (lf 1679499) (lf 2040055) (lf 131951864905756)) (node (node (lf 29140078370853) (lf 999895880608383024) (lf 29140078370853) (lf 29140078370853)) (lf 14430134423) (lf 14167680482238421270592) (lf 12013748250)) (node (lf 1369129474381430828) (lf 70925010329681) (lf 3359031) (lf 693631313797922828)))) (node (node (node (node (lf 1138823) (lf 891789697402585100) (lf 1138823) (lf 1138823)) (lf 101716973625493) (lf 7315693667) (lf 3293521)) (node (node (lf 46731190542357) (lf 122055723565076) (lf 46731190542357) (lf 46731190542357)) (lf 12953575599) (lf 9372026984762365821102) (lf 837761898996252712)) (node (node (lf 121506572230805) (lf 891802891542118436) (lf 121506572230805) (lf 121506572230805)) (lf 5302181903) (lf 17114816747) (lf 1117024661063794740)) (node (node (lf 15503515811) (lf 1071977664975962192) (lf 15503515811) (lf 15503515811)) (lf 6241869907) (lf 3318163) (lf 14899634270))) (node (node (node (lf 1171591) (lf 9445795892225754628108) (lf 1171591) (lf 1171591)) (lf 2023575) (lf 1108016365720846502) (lf 3318163)) (node (node (lf 5838725143) (lf 1062930883168305172) (lf 5838725143) (lf 5838725143)) (lf 1153027620231119024) (lf 2007251) (lf 1035933476740448320)) (node (node (lf 52228882915343) (lf 120958090969136) (lf 52228882915343) (lf 52228882915343)) (lf 5839167571) (lf 9445872513900345131228) (lf 1144046261780856928)) (node (lf 59926672416805) (lf 12839492372788973043740) (lf 3227925) (lf 122057803939920))) (node (node (node (lf 1269899) (lf 120955809267726) (lf 1269899) (lf 1269899)) (lf 16711622809) (lf 7315742819) (lf 3309935)) (node (node (lf 10268893333) (lf 120956614574106) (lf 10268893333) (lf 10268893333)) (lf 126458200121478) (lf 16712114405) (lf 1117018061242564708)) (node (node (lf 6509797401) (lf 129757136912476) (lf 6509797401) (lf 6509797401)) (lf 14295916693) (lf 2105473) (lf 12013649934)) (node (lf 11142328850567662002214) (lf 140202833862815) (lf 3309861) (lf 8707502790911056789516))) (node (node (node (lf 1450127) (lf 84672327663636) (lf 1450127) (lf 1450127)) (lf 16980123821) (lf 8855504637150434525356) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 1071941381092147226) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1925339) (lf 2039929) (lf 1080987066475216926)) (node (node (lf 88255274414894044227608580) (lf 8707854091473201627184) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 9076798001593970114710) (lf 141304358969585) (lf 135800021450778)) (node (lf 132504104607919) (lf 6510321745) (lf 3359035) (lf 7305649320498383061004))))) (node (node (node (node (node (lf 90117) (lf 96766418878476) (lf 90117) (lf 90117)) (lf 417827) (lf 17248821469) (lf 3162439)) (node (node (lf 1812111379) (lf 6493992585651732906004) (lf 1812111379) (lf 1812111379)) (lf 1135012671697354908) (lf 13503584176538450182222) (lf 3309953)) (node (node (lf 1946378253) (lf 8781713113267584204826) (lf 1946378253) (lf 1946378253)) (lf 1679501) (lf 1153058410315284664) (lf 1080990365681238056)) (node (node (lf 125906229469349) (lf 1062958370958999622) (lf 125906229469349) (lf 125906229469349)) (lf 15101255833) (lf 141304358772929) (lf 891811143516471332))) (node (node (node (lf 1335443) (lf 9445624755439914237964) (lf 1335443) (lf 1335443)) (lf 93696104730989123072213014) (lf 16443613413) (lf 3424599)) (node (node (lf 117108525670547) (lf 792714903646765076) (lf 117108525670547) (lf 117108525670547)) (lf 17114325167) (lf 141303419363505) (lf 1026913083346157608)) (node (node (lf 14832345229) (lf 1062939679261327396) (lf 14832345229) (lf 14832345229)) (lf 16040714439) (lf 2072701) (lf 1117024661869101120)) (node (node (lf 3825541157) (lf 9445732885811436437596) (lf 3825541157) (lf 3825541157)) (lf 14967070931) (lf 3244301) (lf 1112510066051481648))) (node (node (node (lf 13355835527) (lf 8117234003248553295886) (lf 13355835527) (lf 13355835527)) (lf 4362543145) (lf 8121016361) (lf 3309929)) (node (node (lf 10671546515) (lf 8781641052375011262484) (lf 10671546515) (lf 10671546515)) (lf 1867980) (lf 1859795) (lf 16107266120)) (node (node (lf 122608365592719) (lf 13288210502) (lf 122608365592719) (lf 122608365592719)) (lf 14295916691) (lf 115457138711704186634747966) (lf 1112470481216372748)) (node (lf 11879686285) (lf 8265136760400524181660) (lf 3162395) (lf 130849870561360))) (node (node (node (lf 9887652997285959254020) (lf 792711605111881742) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12819325083) (lf 16040943843) (lf 3252619)) (node (node (lf 1515673) (lf 7305703371390492999706) (lf 1515673) (lf 1515673)) (lf 876623) (lf 16443547861) (lf 1135043454868357240)) (node (node (lf 1297089473536049176) (lf 130857722298476) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 14832803989) (lf 70927023808577) (lf 1071955127135223822)) (node (lf 131404458745999) (lf 9371954918371161129118) (lf 3457327) (lf 6493920523659648335884)))) (node (node (node (node (lf 90119) (lf 122055186694156) (lf 90119) (lf 90119)) (lf 1466531) (lf 106993846205060452603936802) (lf 3162443)) (node (node (lf 14161191059) (lf 8191093040436098662420) (lf 14161191059) (lf 14161191059)) (lf 4362592315) (lf 140203907735783) (lf 1008892087766876188)) (node (node (lf 51129237069837) (lf 120957285662756) (lf 51129237069837) (lf 51129237069837)) (lf 1695823) (lf 8523833435) (lf 131952938647596)) (node (node (lf 1026919682631049378) (lf 8707854103567829532742) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 136354475983060) (lf 141303956250849) (lf 16577511494))) (node (node (node (lf 2483200005) (lf 1152998479011381260) (lf 2483200005) (lf 2483200005)) (lf 1515671) (lf 1892455) (lf 3277149)) (node (node (lf 954848893111279762) (lf 8781442893991406600212) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362592305) (lf 140753663541424) (lf 1134999474403246120)) (node (node (lf 4228112411) (lf 8707854084876131860516) (lf 4228112411) (lf 4228112411)) (lf 16040714383) (lf 14020102025499227619436) (lf 131956696973384)) (node (lf 11879653543) (lf 16846119067) (lf 3162383) (lf 108859637760070))) (node (node (node (lf 1384601) (lf 8707556835206096961550) (lf 1384601) (lf 1384601)) (lf 12416622761) (lf 6778593321) (lf 3195245)) (node (node (lf 14429642887) (lf 7305649328194964455450) (lf 14429642887) (lf 14429642887)) (lf 98531217821735768226848834) (lf 8389599349) (lf 1026943869671735392)) (node (node (lf 999903581552459918) (lf 130855172161606) (lf 999903581552459918) (lf 999903581552459918)) (lf 981902380739747986) (lf 141304358887615) (lf 16577036300)) (node (lf 130303739076749) (lf 69825364451359) (lf 3326235) (lf 1112511168515915868))) (node (node (node (lf 9961448981879698046982) (lf 8781541969884674048014) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 12953542837) (lf 1639378441399517284) (lf 3449251)) (node (node (lf 85232590957988797898440714) (lf 8707655920994969059354) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1695949) (lf 1040503) (lf 1080956280014962716)) (node (node (lf 15235063971) (lf 8707755012281399296048) (lf 15235063971) (lf 15235063971)) (lf 12618104422856248672278) (lf 70926889394241) (lf 1112485874916261908)) (node (lf 1450033) (lf 53332690051153) (lf 3326257) (lf 8781316788803793485836)))) (node (node (node (node (lf 286739) (lf 8191147079233580695564) (lf 286739) (lf 286739)) (lf 11363716797751741530148) (lf 15504007331) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 108861583835156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8523341883) (lf 9372026984762366017742) (lf 131951999672350)) (node (node (lf 51129237020685) (lf 7305703376888051138596) (lf 51129237020685) (lf 51129237020685)) (lf 5436465167) (lf 16980599019) (lf 1080987067548958766)) (node (node (lf 11745435815) (lf 8781713137456840015942) (lf 11745435815) (lf 11745435815)) (lf 136354475966616) (lf 9482770504547611443392) (lf 2023504))) (node (node (node (lf 4764852231) (lf 8781650055176219508748) (lf 4764852231) (lf 4764852231)) (lf 1564839) (lf 131407143526599) (lf 3211615)) (node (node (lf 1237015) (lf 8781541973183208931348) (lf 1237015) (lf 1237015)) (lf 141300197744817) (lf 111830139851395718072385586) (lf 1116994971498381370)) (node (node (lf 4228112399) (lf 8781713118765142343716) (lf 4228112399) (lf 4228112399)) (lf 184723389923400) (lf 141304224653533) (lf 1080990369439334496)) (node (lf 828759099802173604) (lf 12839492374438441861204) (lf 3293455) (lf 1112518863621029958))) (node (node (node (lf 221195) (lf 96766553096206) (lf 221195) (lf 221195)) (lf 12953526425) (lf 1621361843262521384) (lf 3342701)) (node (node (lf 3825410069) (lf 96767358402586) (lf 3825410069) (lf 3825410069)) (lf 126458200178887) (lf 8389566517) (lf 1117015862219309152)) (node (node (lf 4362330137) (lf 15972810832) (lf 4362330137) (lf 4362330137)) (lf 1531287650685304852) (lf 9445881521099734106302) (lf 999897532962947084)) (node (lf 34637904994319) (lf 105785658228184424664121374) (lf 3326241) (lf 78074720927756))) (node (node (node (lf 11745353871) (lf 9445723835731228196878) (lf 11745353871) (lf 11745353871)) (lf 12953493661) (lf 139104396091621) (lf 3375485)) (node (node (lf 102815008776339) (lf 990876586591518746) (lf 102815008776339) (lf 102815008776339)) (lf 1794255) (lf 2089207) (lf 1080987066340999196)) (node (node (lf 88255274414894044227608610) (lf 1062946276331094064) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 14967038151) (lf 14167680481138641207360) (lf 16577151002)) (node (lf 1369129474381430824) (lf 6510338129) (lf 3408183) (lf 8117261023746805940236)))) (node (node (node (node (lf 1204359) (lf 8117459182130410602508) (lf 1204359) (lf 1204359)) (lf 12148056213) (lf 7852630117) (lf 3342673)) (node (node (lf 46732801155093) (lf 129752305074196) (lf 46732801155093) (lf 46732801155093)) (lf 12953575583) (lf 9372026984762097385646) (lf 864783496760524840)) (node (node (lf 10537361549) (lf 8117459195324550135844) (lf 10537361549) (lf 10537361549)) (lf 7449862223) (lf 17114816731) (lf 131953878171706)) (node (node (lf 15503581351) (lf 1062971565098647632) (lf 15503581351) (lf 15503581351)) (lf 8255152219) (lf 3416479) (lf 16577708126))) (node (node (node (lf 1237127) (lf 9445804899425009385484) (lf 1237127) (lf 1237127)) (lf 9076653869361316282518) (lf 1108012517094375590) (lf 3342687)) (node (node (lf 84023517438318590189256710) (lf 1071938082557263892) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 581699) (lf 2007219) (lf 131954281373760)) (node (node (lf 87421577519247) (lf 122057602613296) (lf 87421577519247) (lf 87421577519247)) (lf 6107619411) (lf 2089087) (lf 1117024664285020260)) (node (lf 59926672416781) (lf 12839492374438441811996) (lf 3326229) (lf 135804584968272))) (node (node (node (lf 1155085) (lf 122055320911886) (lf 1155085) (lf 1155085)) (lf 1531963) (lf 13355992209000642732130) (lf 3482023)) (node (node (lf 1253527) (lf 122056126218266) (lf 1253527) (lf 1253527)) (lf 1035945575865442438) (lf 16712114389) (lf 131956831207435)) (node (node (lf 6510092313) (lf 130856648556636) (lf 6510092313) (lf 6510092313)) (lf 1810645) (lf 70927023841401) (lf 1112497969141694478)) (node (lf 11142328850567594819598) (lf 140202699579551) (lf 3375401) (lf 8781289767206029213708))) (node (node (node (lf 1450125) (lf 7305604288900155785236) (lf 1450125) (lf 1450125)) (lf 16980123805) (lf 9298240007368015970476) (lf 3408255)) (node (node (lf 8043618171440365453450) (lf 1153006175592775706) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1794187) (lf 8658034745) (lf 1080990365010149406)) (node (node (lf 125905424130211) (lf 8781641067768174051376) (lf 125905424130211) (lf 125905424130211)) (lf 15101255893) (lf 141304358969569) (lf 990890334647713818)) (node (lf 132504104607917) (lf 8657838173) (lf 3391803) (lf 738667310071709708))))) (node (node (node (node (node (lf 155653) (lf 108861046964236) (lf 155653) (lf 155653)) (lf 417811) (lf 140752589668572) (lf 3227975)) (node (node (lf 1812127763) (lf 7305649324896429572116) (lf 1812127763) (lf 1812127763)) (lf 1135012671697289372) (lf 13503516619794991923246) (lf 756688309610414104)) (node (node (lf 6241361947) (lf 96768029491236) (lf 6241361947) (lf 6241361947)) (lf 15906611405) (lf 2056315) (lf 1117024660258488360)) (node (node (lf 810742502202319010) (lf 1071965570347958342) (lf 810742502202319010) (lf 810742502202319010)) (lf 16711868569) (lf 141304224751857) (lf 98417297195044))) (node (node (node (lf 89070240874630) (lf 990868890010124300) (lf 89070240874630) (lf 89070240874630)) (lf 1515699) (lf 15906676901) (lf 3473751)) (node (node (lf 117108525703317) (lf 8117360107336654782484) (lf 117108525703317) (lf 117108525703317)) (lf 17114325151) (lf 141303419347121) (lf 1035920282600914984)) (node (node (lf 990878240020267148) (lf 1071946878650286116) (lf 990878240020267148) (lf 990878240020267148)) (lf 13893165199) (lf 68727732019293) (lf 1035951066443415624)) (node (node (lf 3825606697) (lf 8781713149551467921500) (lf 3825606697) (lf 3825606697)) (lf 16846151899) (lf 3260685) (lf 1112518862144634928))) (node (node (node (lf 13355901063) (lf 8707529813608332689422) (lf 13355901063) (lf 13355901063)) (lf 4362543129) (lf 6912811049) (lf 3391851)) (node (node (lf 14429642899) (lf 8707863083279293595668) (lf 14429642899) (lf 14429642899)) (lf 1867988) (lf 1859763) (lf 136348770959432)) (node (node (lf 855771350710796430) (lf 120959567364166) (lf 855771350710796430) (lf 855771350710796430)) (lf 14698602707) (lf 115457138711704186634616894) (lf 806229005090111500)) (node (lf 15906250925) (lf 1826911) (lf 3195163) (lf 135805658841168))) (node (node (node (lf 11611119757) (lf 8117360104038119899150) (lf 11611119757) (lf 11611119757)) (lf 16845889723) (lf 16846282987) (lf 3375481)) (node (node (lf 1269787) (lf 792718202181648410) (lf 1269787) (lf 1269787)) (lf 647179) (lf 16443547829) (lf 1144050654123114616)) (node (node (lf 2617548835) (lf 891809488611885104) (lf 2617548835) (lf 2617548835)) (lf 16443416725) (lf 70927023611969) (lf 1153019920428040206)) (node (lf 1071961176731410598) (lf 9371954918370892693662) (lf 3178801) (lf 666609716033650700)))) (node (node (node (node (lf 155655) (lf 129751768203276) (lf 155655) (lf 155655)) (lf 1466515) (lf 15504023779) (lf 3195211)) (node (node (lf 10403111059) (lf 8707601874500905631764) (lf 10403111059) (lf 10403111059)) (lf 8523358271) (lf 132507192058031) (lf 1116978478823964700)) (node (node (lf 1946329101) (lf 122056797306916) (lf 1946329101) (lf 1946329101)) (lf 5436465223) (lf 8523833403) (lf 1080987067414741036)) (node (node (lf 1026919682631073957) (lf 8781641079862801956934) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 123159665344664) (lf 9482770506747171700960) (lf 655411))) (node (node (node (lf 1105927) (lf 8191345237617185357836) (lf 1105927) (lf 1105927)) (lf 1564851) (lf 6913024071) (lf 3293533)) (node (node (lf 954862087250813074) (lf 891794095449096212) (lf 954862087250813074) (lf 954862087250813074)) (lf 4362543153) (lf 140753663525040) (lf 1144006673658003496)) (node (node (lf 6375596059) (lf 8781641061171104284708) (lf 6375596059) (lf 6375596059)) (lf 53331750412361) (lf 17249050875) (lf 131956831207496)) (node (lf 11879653541) (lf 9224371956933029675162) (lf 3211535) (lf 135802974240838))) (node (node (node (lf 11275534470) (lf 90169483231246) (lf 11275534470) (lf 11275534470)) (lf 12416622745) (lf 8120770601) (lf 3244397)) (node (node (lf 7895918115861830975622) (lf 738675006653104154) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 98530627489893313900199942) (lf 8121131093) (lf 1035951068926492768)) (node (node (lf 999903581552427150) (lf 14764703824) (lf 999903581552427150) (lf 999903581552427150)) (lf 1744981) (lf 140204578824383) (lf 1112497969007476748)) (node (lf 15906218125) (lf 105785658228184424664186958) (lf 3178785) (lf 1112518865097424988))) (node (node (node (lf 9961593097067773902854) (lf 8191345238716696985614) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12550840493) (lf 1639370194860933164) (lf 3506553)) (node (node (lf 87421711769747) (lf 891797393983979546) (lf 87421711769747) (lf 87421711769747)) (lf 1794253) (lf 974951) (lf 1080959578549895196)) (node (node (lf 1017911383462019235) (lf 8781541988576371720240) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 12618104419007622332438) (lf 70926620958785) (lf 135799618797588)) (node (lf 35737416622121) (lf 70925010329693) (lf 3375413) (lf 6051225687487578062860)))) (node (node (node (node (lf 548883) (lf 8707655913298387664908) (lf 548883) (lf 548883)) (lf 11363716797751741530132) (lf 15772442787) (lf 3244369)) (node (node (lf 1220629) (lf 9932767252) (lf 1220629) (lf 1220629)) (lf 4228243487) (lf 9372026984762366017710) (lf 1116979578335592478)) (node (node (lf 86322065875085) (lf 8191147092427720228900) (lf 86322065875085) (lf 86322065875085)) (lf 6375989319) (lf 16980599003) (lf 131953475518516)) (node (node (lf 15503532199) (lf 999920069864292432) (lf 15503532199) (lf 15503532199)) (lf 1794139) (lf 9482761497348356702400) (lf 14764703795))) (node (node (node (lf 4764917767) (lf 9445732841830971326476) (lf 4764917767) (lf 4764917767)) (lf 1564823) (lf 131407143297191) (lf 3277151)) (node (node (lf 2080579607) (lf 990873288056635412) (lf 2080579607) (lf 2080579607)) (lf 17248559289) (lf 2023669) (lf 1008911878976176192)) (node (node (lf 6375596047) (lf 108863462883376) (lf 6375596047) (lf 6375596047)) (lf 184724396580942) (lf 17249050861) (lf 1117024664016584800)) (node (lf 1417261) (lf 12839366271999406669852) (lf 3326223) (lf 1112519963132674118))) (node (node (node (lf 1155211) (lf 108861181181966) (lf 1155211) (lf 1155211)) (lf 16711688377) (lf 1925227) (lf 3162479)) (node (node (lf 1261038683667218452) (lf 108861986488346) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 117661570228358) (lf 7852433461) (lf 1135030260728823904)) (node (node (lf 6509813785) (lf 17180917840) (lf 6509813785) (lf 6509813785)) (lf 1745107) (lf 9445881521099733975230) (lf 1112518859728715788)) (node (lf 61026184060943) (lf 105785658228184424395685918) (lf 3195173) (lf 7305550241306580729868))) (node (node (node (lf 7600842271574514024582) (lf 8781650056275731136526) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 16980123829) (lf 132507057823917) (lf 3416479)) (node (node (lf 6862900449933387776138) (lf 999883785980477466) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1925327) (lf 2023655) (lf 1117024659453181980)) (node (node (lf 88255274378863047984037892) (lf 1071953475720052784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14967038103) (lf 141304359002361) (lf 891811142845382682)) (node (lf 1369129474381414440) (lf 8657838175) (lf 3424567) (lf 8781343810401557757964)))) (node (node (node (node (lf 1335431) (lf 8191246158425383026700) (lf 1335431) (lf 1335431)) (lf 16443154597) (lf 7315693605) (lf 3162451)) (node (node (lf 83418980732527781374738436) (lf 130851816718356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 17114341567) (lf 9372022478413690945710) (lf 954855489308098600)) (node (node (lf 14832345243) (lf 8781541981979301953572) (lf 14832345243) (lf 14832345243)) (lf 6375989263) (lf 17114816699) (lf 1117024661466447930)) (node (node (lf 8486285992611741450374) (lf 1153043558988234832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6241869851) (lf 3383707) (lf 15839158380))) (node (node (node (lf 1368199) (lf 81373390077966) (lf 1368199) (lf 1368199)) (lf 1515577) (lf 1108016365720617126) (lf 3514795)) (node (node (lf 10268893331) (lf 1153002877057892372) (lf 10268893331) (lf 10268893331)) (lf 680003) (lf 2023651) (lf 1116998270033264704)) (node (node (lf 105014032031887) (lf 129754184122416) (lf 105014032031887) (lf 105014032031887)) (lf 102157552558725185994768402) (lf 70927023726687) (lf 1117024664419237990)) (node (lf 59926403915789) (lf 139103322218709) (lf 3227927) (lf 129754385449040))) (node (node (node (lf 1206980094170578948) (lf 129751902421006) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1414164371814629402) (lf 16040960235) (lf 3359091)) (node (node (lf 12416393365) (lf 129752707727386) (lf 12416393365) (lf 12416393365)) (lf 5436416071) (lf 16712114357) (lf 1117019160754192486)) (node (node (lf 1297071879068287000) (lf 140752253354076) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 14832803989) (lf 70927023841377) (lf 990890333842407438)) (node (lf 131403519221927) (lf 9371954918371161194702) (lf 3359023) (lf 9445372553860781031436))) (node (node (node (lf 11812323468) (lf 693635711844433940) (lf 11812323468) (lf 11812323468)) (lf 12148121757) (lf 9298226494919463764140) (lf 3441023)) (node (node (lf 8043618172539877081226) (lf 8707854079378573721626) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1053962173398220938) (lf 13872528070710259515448) (lf 1117024659587399710)) (node (node (lf 99517413499043) (lf 8707863098672456384560) (lf 99517413499043) (lf 99517413499043)) (lf 16711868629) (lf 141304358969537) (lf 999897533902471194)) (node (lf 16174686381) (lf 8657838161) (lf 3522875) (lf 8117306059743079727116))))) (node (node (node (node (node (lf 286725) (lf 9395896332) (lf 286725) (lf 286725)) (lf 1482931) (lf 1859683) (lf 3375433)) (node (node (lf 10134659219) (lf 738671708118220820) (lf 10134659219) (lf 10134659219)) (lf 1135009372759752860) (lf 13503584176538449985582) (lf 1116976279800709144)) (node (node (lf 15944730714125) (lf 108862657576996) (lf 15944730714125) (lf 15944730714125)) (lf 14832738445) (lf 8523849851) (lf 1080969475228434476)) (node (node (lf 1026915284316102818) (lf 1153030364848586822) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 15101239449) (lf 141304224751841) (lf 12013928496))) (node (node (node (lf 1409392645) (lf 999876089399083020) (lf 1409392645) (lf 1409392645)) (lf 1564857) (lf 16443547813) (lf 3178845)) (node (node (lf 117110136316053) (lf 8191147083631627206676) (lf 117110136316053) (lf 117110136316053)) (lf 9371810785588751483038) (lf 132507124990128) (lf 131952670761000)) (node (node (lf 1302559) (lf 1153011673150914596) (lf 1302559) (lf 1302559)) (lf 16040845519) (lf 70926889492573) (lf 131956428505160)) (node (node (lf 10920724719606218145828) (lf 8781713150650979549278) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14967070875) (lf 3293453) (lf 108857020432435))) (node (node (node (lf 13356032135) (lf 84671925010446) (lf 13356032135) (lf 13356032135)) (lf 3825541145) (lf 8121000009) (lf 3539307)) (node (node (lf 10671546503) (lf 8781713109969049321492) (lf 10671546503) (lf 10671546503)) (lf 15302557900) (lf 9224480056518695862450) (lf 139647305891912)) (node (node (lf 999886538786652302) (lf 122059079008326) (lf 999886538786652302) (lf 999886538786652302)) (lf 14430134419) (lf 141304358985967) (lf 9395658764)) (node (lf 11611185293) (lf 69825498701911) (lf 3277083) (lf 140754065293392))) (node (node (node (lf 918828892453707914) (lf 8707655914397899292686) (lf 918828892453707914) (lf 918828892453707914)) (lf 16845856923) (lf 1941613) (lf 3408249)) (node (node (lf 85232590831888008332066826) (lf 8117360110635189665818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 876635) (lf 16443416757) (lf 1144052853146370172)) (node (node (lf 6644080675) (lf 8117459201921619902512) (lf 6644080675) (lf 6644080675)) (lf 1761367) (lf 70926889590881) (lf 12013699092)) (node (lf 1071953480082833550) (lf 9371950412022486253726) (lf 3211569) (lf 8117234002149041668108)))) (node (node (node (node (lf 286727) (lf 130851279847436) (lf 286727) (lf 286727)) (lf 31339638464533) (lf 15772459235) (lf 3342667)) (node (node (lf 14161207443) (lf 9445471637450629873684) (lf 14161207443) (lf 14161207443)) (lf 4228341807) (lf 140203907735727) (lf 1134992877333479452)) (node (node (lf 6241361941) (lf 129753378816036) (lf 6241361941) (lf 6241361941)) (lf 6376005711) (lf 8255266875) (lf 1117024660526923820)) (node (node (lf 3154452519) (lf 8707863110767084290118) (lf 3154452519) (lf 3154452519)) (lf 136353804877976) (lf 9482770506747171700928) (lf 1466448))) (node (node (node (lf 1543626759) (lf 8707854071681992327180) (lf 1543626759) (lf 1543626759)) (lf 1466535) (lf 7449927751) (lf 3342685)) (node (node (lf 954862087519248530) (lf 8117459186528457113620) (lf 954862087519248530) (lf 954862087519248530)) (lf 8657575985) (lf 1007699) (lf 1116988374428614702)) (node (node (lf 2080563215) (lf 8707863092075386617892) (lf 2080563215) (lf 2080563215)) (lf 1513262256791076936) (lf 16980599021) (lf 1135033558256894024)) (node (lf 12416524453) (lf 1810525) (lf 3244303) (lf 1112510067527876678))) (node (node (node (lf 106507) (lf 7305649321597894688782) (lf 106507) (lf 106507)) (lf 16711622837) (lf 1621361843396968488) (lf 3260781)) (node (node (lf 1253401) (lf 8117306067439661121562) (lf 1253401) (lf 1253401)) (lf 98531217785703672605851654) (lf 8121131061) (lf 131956428857440)) (node (node (lf 8191210140077751713934) (lf 14898937936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 51132995624981) (lf 140204578693311) (lf 98415686582284)) (node (lf 1062946280693858444) (lf 105784551419033653416149022) (lf 3211553) (lf 5460875833932270125068))) (node (node (node (lf 9961593105863866925062) (lf 8707854072781503954958) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12550840477) (lf 1639378441399517228) (lf 3187075)) (node (node (lf 102815008792731) (lf 8707755000186771390490) (lf 102815008792731) (lf 102815008792731)) (lf 1925325) (lf 974935) (lf 1008892084880998428)) (node (node (lf 1351717) (lf 990888681219424304) (lf 1351717) (lf 1351717)) (lf 14430134471) (lf 14167680482238421467232) (lf 806234503587856410)) (node (lf 1369121227842879528) (lf 6510338141) (lf 3391797) (lf 84671790792716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8781442889593360089100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12416622757) (lf 1876069) (lf 3260753)) (node (node (lf 29139004497941) (lf 120956211920916) (lf 29139004497941) (lf 29139004497941)) (lf 8523341871) (lf 8855513644349823500462) (lf 810740301231980584)) (node (node (lf 10537361557) (lf 8707655926492527198244) (lf 10537361557) (lf 10537361557)) (lf 7449731143) (lf 16980598971) (lf 1080987067951611956)) (node (node (lf 11745419427) (lf 1062970465587003472) (lf 11745419427) (lf 11745419427)) (lf 6376104027) (lf 3162371) (lf 14765416540))) (node (node (node (lf 4765048839) (lf 8781713105571002810380) (lf 4765048839) (lf 4765048839)) (lf 1368215) (lf 1108016365720846534) (lf 3293535)) (node (node (lf 5838675991) (lf 999880487445594132) (lf 5838675991) (lf 5838675991)) (lf 141300197695665) (lf 2056437) (lf 1026926277485690944)) (node (node (lf 6375858207) (lf 11811815472) (lf 6375858207) (lf 6375858207)) (lf 184724396580936) (lf 16980549869) (lf 1135039062526099552)) (node (lf 26941055082509) (lf 12839492374438441861148) (lf 3195157) (lf 135804450734160))) (node (node (node (lf 1171595) (lf 9530114062) (lf 1171595) (lf 1171595)) (lf 16711622825) (lf 7449976939) (lf 3285391)) (node (node (lf 10268893333) (lf 10335420442) (lf 10268893333) (lf 10268893333)) (lf 126457663250566) (lf 16980582645) (lf 1144037459983581280)) (node (node (lf 6510092319) (lf 122060555403356) (lf 6510092319) (lf 6510092319)) (lf 14295916693) (lf 9445881518900173848766) (lf 1112519959240359948)) (node (lf 11142112670088899641358) (lf 140202833862871) (lf 3227941) (lf 8190993956846249820172))) (node (node (node (lf 1171597) (lf 8781713106670514438158) (lf 1171597) (lf 1171597)) (lf 12953428125) (lf 9298240007368016167116) (lf 3359103)) (node (node (lf 8043492070650799079562) (lf 1062934181703188506) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1695883) (lf 2023639) (lf 131951999123486)) (node (node (lf 88255274414891845003001860) (lf 8191345257408394657840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430036119) (lf 141304359002353) (lf 1112497969947000858)) (node (lf 12953460911) (lf 70925010313297) (lf 3522871) (lf 90169349013516)))) (node (node (node (node (lf 1204363) (lf 8707754992490189996044) (lf 1204363) (lf 1204363)) (lf 9002839869819446395028) (lf 15906676963) (lf 3391829)) (node (node (lf 83418980840614172431630340) (lf 140747421515796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12819325087) (lf 141303419363565) (lf 963862688562855976)) (node (node (lf 10537312397) (lf 990882084149657636) (lf 10537312397) (lf 10537312397)) (lf 7449731087) (lf 16846119099) (lf 131954280824896)) (node (node (lf 1384489) (lf 8707863122861712195676) (lf 1384489) (lf 1384489)) (lf 6376087579) (lf 3178765) (lf 1112497971423395888))) (node (node (node (lf 1630343) (lf 6493920524759159963662) (lf 1630343) (lf 1630343)) (lf 3825639449) (lf 8121016421) (lf 3195235)) (node (node (lf 10671562903) (lf 8191345242015231868948) (lf 10671562903) (lf 10671562903)) (lf 811075) (lf 2056419) (lf 1135012668542779456)) (node (node (lf 122606218076303) (lf 130853695766576) (lf 122606218076303) (lf 122606218076303)) (lf 14430150867) (lf 69827243663455) (lf 806222408020246540)) (node (lf 11879686309) (lf 123709890928797) (lf 3375385) (lf 135805524607056))) (node (node (node (lf 1206988890263601156) (lf 130851414065166) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1414197357364863026) (lf 15906726115) (lf 3391859)) (node (node (lf 1253525) (lf 130852219371546) (lf 1253525) (lf 1253525)) (lf 180325276262470) (lf 16980549861) (lf 136355549110392)) (node (node (lf 1297089471254331416) (lf 129757271130206) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 2007253) (lf 70927023841345) (lf 1112510063769780238)) (node (lf 131404458762415) (lf 8265145767599913156766) (lf 3408175) (lf 5682263784414951669772))) (node (node (node (lf 1204243) (lf 8117261028144852451348) (lf 1204243) (lf 1204243)) (lf 864793395117523100) (lf 1957999) (lf 3473791)) (node (node (lf 1286173) (lf 8781641055673546145818) (lf 1286173) (lf 1286173)) (lf 1810637) (lf 17249018101) (lf 131952670212136)) (node (node (lf 125906229436579) (lf 8781650074967428808752) (lf 125906229436579) (lf 125906229436579)) (lf 14430150809) (lf 141304358904033) (lf 1062947928685772826)) (node (lf 434227) (lf 15101321437) (lf 3350935) (lf 8191093036038052151308))))))
set_option maxRecDepth 524288 in
private def p16944 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x122c4bb81bb087a01340cf84bb07260d8445f83c70b4e18e432885e908de07d429182a90b2112ee17782ed0b0a140427f823b098e0a7c290443d81be0dfc45f82c5021a105c1de440985fe1f243e589a105de0bac24c85470a96131c11d84ff06be038c1c943e580e6078c246823b0dee038c0aa86e882b7033c0ad804d033e07d21f0c6390bd10f1e0278027021a01721dec02700c626ec23643898c72194217dc30300cd0bde1f282f307c1094e2798554831f094c0c789df0da50a3e30782e884f70cc413cc5a90bfe186a13ac6710c9509ce1c183e684d7044447342598cf219da129c18f0d7907ee1cf813901cd07e604180e6833b039c0acc5c30b3d053e318866f0c2102f633c85f8814b0a8c24b409789e2095c281402189e2140a00cc097004215b42b08019017a1024052851d0aba09ec12982fb05e213cc135829d0a220dfc0a7855305720e241e184a10a7102960ac80a48043006405e809700421a840ce86cf03f2110c22486cd0d96103426f8473085209e40c241f9803209d40cec097017a1a8400c80a50a221b3c279844308921b341e386ca82b31aec288843c814b09cc26e4019881217c404b80bd014a12ec0ac818f051e096414e851703f213cc12982fb05ee016402b802100320ae40a281fb050e081c11d819d077a155c2a983df097e0dcc21b415981b2056225dc68b0ace1a3a0acc59d02b102962f8840905e2016402a8125014a0b021c4c4f305f60bdc25b84bb0aaa0e241ef45f1817a0bec178835b0781147628e86a6842b07fc10a45db89e614442a840bd88120e1c05e459d80b201540868101021e1fca2cdc1ff013608522b5c59d0bf2097a284c4f50a111576356844d0d8d147622686c28a2f0164134c2090a3a09a226ec6c10ada1b5a26dc66b0cd110f634d84f30886112435c86b7078f122c20684390466154a12cc2590dae156c36a42598ace158437341f980ae07e412c43bd80420064245848f03390a3e36785670dc109ce2b085630d69096624781e6834f135c333418f831e1b542b486b4831f159c2b686be812f025c178814b86b60b020a3c387009902ce0a382350295025e12c80b30d62016402a80bd04e604943468159012e1a1c1c386d300b201541fd81a682b3016402a818f02b109ce1b080bc84d713cc4f8424782be168433885ce829f0a940a741ed81be02aa0d3c10d02021fca0acc05900aa05620c7c9e713d105664f3887e816702cc05ec2f1058102ce12c80b305ee006405e838706f61a1c36282d50d9202dc27784450dba056413586b309ea1b7c4f982730d5d056612c80b3017a0dec36486c505ee006416a83870d0e111436e84f509de02dc27386bd02b21b942af828d0dbe1b8c4f983bd0d5e063c0f681a70a7211cc22586d8834f13d412384bf0a2e10ec35982290402088c2f8859d0b7e176c06a81a7012a05bc10f415984b202cc1bd86c505ee006416a84450dba13d40ac828f0916154c25f8436851f096436f415989ea08cc21e86de817b139c103825901661b4c05e86c909ee0cfc36281590d7a19fc2b586e30a22131c222844b0dba103436c415984b202f4364837f0d0e1b4c13a86e30aba1b9414e814f02aa1a520a7c05900ae03240a740bd84b21b7c36982fb05ee0d9c05e84f307ba1b941e3879a817b096436980b309b602f4372855d04ea1b8a05ec0bd02b109ce1008247031e0a3c11185f30b3617ec26e41598d0e1b4c13981590d191376147827513c21b8a05ec29d06ce02f436285570916111436e44db86ce19fc4f2848b0dba1114362424f89e21374127850284b313c412c850309b2136c32e45c18cea170232ec2f1058d17be2ce865d09651426206843a887b122c21e44d78cea17ba12cc259081300640264389804200642a98555091e122c1ba89ea81671aa427883890d4202cc34d89e309ae140c12c815b0d0902ce1c486a10d4e13c402c80210032095428184b70976132426c84d709b6137435186ab0d3a1a5c2ae81ff0d5a0a742aa855304d20f14247848b0d321a940ce850909da102411d80b306ea1a7c19c89c513690e2600c838893e7066c246843c87130e2402649f1853a144405e855493df144426340bd85f60bdc02c8057004200641ef80bd028927b6272821e93d7067411d49e982221f7a4f3c103020a1f9a0a7c3db029d279636982fb05ee1af433f856b09e61b8c28885510aa60a941ef421f840e087a4f1c6ab0d3615ac350493d81be0132482c905127a06f440149e18a12097a4efc56b0dc507a602b805500f9079e0f3823303d127760b4819c93b70e8407b49d9897e10a215bc4f50332104c21c42b3856e0acc11d464386e60b522ccc5990c8519fe37286d30aca1af232dc67f0bc7196c2f149d7832a10f205ec0bf017a0f7c17d802493ab066c206843893a700a40db805f03de168433885e693a30edc4e7c5a50c57195c31549cd88ba0bf22ecc6390bb1272e0ea806e93930e9c17e49b9805226e402fc04f00bd01be028806e938f094c15c49c5896618844e1c6750cbd180e3378602938300cc03749bf8b3e16ae33785aa8b8719bc2e149bd8b8a19c42d649bb8ca218e42d349b982ea168c2ebc6630bad26de20e846c84bf080412f49b586720daa4d9c327093526c627a8195047526be1958074935b05ec01249ab86060b0a4d4c1950871) (ReplayFast.packedGroup 6 0x19c61b2867094130e9c08a8642940f044402e43dd864e0f72502c10b073a0ed2501c5b50c3528061fc83308a67152417b43c18a660f02302c6050c2927fe13c805c93fb0ca41ef49fb88da26ec02f49f984f2017a4fbc39d05d11796013805e8aab07bc03885ab0bc9037606e855493eb006c02649f3874e05324f8c3030d510e8e1d283a313a527ae019831900d927a61bb82d493cf0f3c1b382d48c3f0c8c30f49e583aa01c24f1c03f0bfd272e18f89ca8b5f075434c85af0c0a191a4efc52707f60eea4edc23703c90dce1b9843905b5275e041821893ab0a7c07d45bb87560ea44e9446388c61ac2147c5bb051d274e20f8423098d27262a483e693871ab41ae85b50c5d16ce32c85b28ddb129c37649c18332104c0b649b5872a0ed24d7c1270c851f2e22b846c8d670c0416182c1083e1acc3e586b09353038c06d823a8d030e7410c83ef0b861a024d1c12d0a71137e26f842890e707840f1823a90db05040a1823a8d5b0fbc35647cb87560bf23cdc08901f505fe0bf80248dd317f42594219825a0e7c07340e181c208620e0c30103811b9e33182c68cff04f433f46e588be0bf2371c3010d511b861ac86628a630e74094853101cd1b7e30786a08db3038436c46dd809a06b403e46d981ae08ea36bc04704750d7618e835c83f304a40fc806c8dab020c04e435d826a01b20f6c08906ba07b2369c033063204a408186cf80da26fc02e46cd88ba1a8602c86a0838310940e046cb87da0eca364c3090396019a363c1b700bd1b1618e813900e11b0e18b842f0595117e230845f098d1b0618082fc88f3008c0c341c188ba070423c46bf84ae06ca35ec301084a0b0a35dc425058d1ae620684388c8f0c5c32346b783a207ba35ac523077111e625084788d67118422f86b186aa0d7c26346af873a03aa356c39707691aae2d4805c8d530d8416046a78686024a1eec54907b90426041810901cd031e06180c7004914c629885b100d91a9604180e68d47149c23846a1864e272234fc2c10d3b138c214469b807e0092343c52708dd1a0e067809c8d03189c1da4679864a010c0e880748ceb0e74074467186b2131a337c5fd0d0119ae089802700c5198e2108427098d198626c840d085119562e1839d0caa039a32ec5c3073a03ac32ac0150b79191e21782ce8c8b17f412f4643811203da320c32305a918fe192804300e918f60ea86988c7304e40fd8487801a01b20d8c45703aa121a0d5c1ab036208ea29cc0530a710ef602783bc820f009c0834601861a1a1a2a5c32b0a9507ee02981fa8bff0c84321425d840209721b5c4ef06d513f627789b489d313a427e436d89de0db22a2c4eb0a89150627585408a8713ac2a142d185760b42130c20104c103ae02980ea81d3014c07442cb85760b2a167c2bb059d039e02980e680e30144038421383fe084a035c05100d501b6028806c859b0aec166405d809e0172030c04f00c1018e02780628bf30c342fc45fd8c0217f2111c66b0445172e2ff85ca8b7717fc2dd45b58bfe16d2205c67108150ba633882e88bab19c42ea46098c7a1822318c6750cb917ce33a85f28bbb19e42ee461d8c721a0a05dc6630175183633186408c0b198c302433d8cde0cf22dec66f0b79005e33780168c1719bc32a45f58cde18c2259c6610965116e323845a8be7191422d440b8c7e102a19ec61d06790ba630682e88b7b182c17442238bea088a2cbc5f3044502ee2de80ba802f165c00b4699863201444e042fb80aa0bea34bc05913b51a5627a89d48d1f13d44eb40f980b203e207ac05901e903ee02c80fa81fb016407e465780ae26ba03ac05700e9154627985508aa713cc2a940f780b203da033c05500cd155e279855681270834049443b89ea10ea21bc4f5086d18d627a89a8887313d421c416d841605b21bcc4f706f100662ac8018833b195c31a4107809e041c041819d00c51a3619182fc87870bfc1e146598c7219620a5c53d090d00f617f814a807700ec01e823a8d17088c2fa866b0bc20762343c2dd0665164e20085928d0b088c25989c30be519fe09d823a8bef088c30085f68b8b19c42e2467787b60e322d0c6710b41152e2a581e3093119a61fd83b68bd717fc2f5465f867e131a32ec65f0965194600e81848c9717a4309462d8c9619c430945b78ce216da2dcc6630b71188e33586228c53064c0f245c78a92171a2e9c5ff0ba5187e17e860f88ca118c263456d80ae15b22fdc37d0b2117e6188830f132117062e0861e85cb152424c4219843202b20fcc2e505c207e22f8c34d077116a62ff85a887870d6c1e145d18cae17422f4c6710c51171e20083e28b3b0abc0f8456d807201d22b3c3e10c31158627b84f307cd15560d7804c87cb0c4c1f2855507f20bfc2b083fd10e6010c17586428ac30bfc1fc83e5061e15761fe89a287cb0f942aac3f905fe0c344a2453982060f1c041819c8a63195c2e34503894612621f2c3e506220c4c1f483f90a0514b62968531098d147601f82d68a2f06844e9450385da0bac1b983dd0a92140c02186428a070bfc43843e586020f9227fc361015513761c4862c89770bc421ec20d04160092204c9bb08dd0f96186830f065a0c4418982e505c60fe417f830307d20bc4175899f105a26843e587c9131221b402182d505ae0dbc1bb8433086a0f944d784090946)) (q (ReplayFast.packedGroup 6 0x22d2398ca2300bd110e398872d08861bfa243c11111810dc60948487146d0d2e1b8834a95c7042c31c4875862221d247ec10311f92b860948a3695bf04d44f54add807e24f20eec1dd15b9190e08b8642830b081c105818495bb077c11d4adb8222043444443dd88020f7223cc1bf023a11e434b40e18112038256cc3ad05f92b5e18e85bc8f37149c3cd4ad5807e0b62569c45708d52b461cb83b2815f008c05749fb837e27ea567c1110cd3149c3344acd89d613b42414aa184362a82525c3ef14952abe0438aae959705ac0124ac986f20e3a299c4010a65085e10b823a958f0e8407e4ac582060862561c367071d2b064f1895e957f0c3c4d3490f836e243a55ec367024e1aba55dc4f709e60bda55cc42f08a12ade3168470956b0a640f24ab388ae0c5c2de4ab1853a155a2b9c3fb0ae52abe04481488ae70abc2938572927f014c49f479b88ae11ba08ac1150f352a3e0298a8e93b717bc332427d84fa062249fc39d1475164e11a89da86d3081c105818882c7115c49f40d187f225da05dc5490b250266155813702c202640b14081835e06a411d4035810200d40688369017503ee08b80fa955b10dc3964a9f81862a7a0d3c1a704b119e609386789557078c31f429b955618fc14d82a50b212aae15182990b212a561928a948d4b04043524aa7873a2a9a2f3c2af0bce1a8a554c09b02bd2a9e08283b48287078c0a18656954b0abc1fa8160811b023407e4aa3825a0e7c1e745e783ea09d42f34aa18112045c0544a9f853e03cc0a44a9d80ee201a54dc2af03e92a6602b803908792a5e47989d7116921fe0868103022221fa54ac4f509ee010c16d49f986220c3c4d040d987e2255a066c9f906650106020814106ea021c06c80cc952713d416d4a9182221ab20f6c2eb03d92a3e187839f0b792a361ce839711e903a61cf812d01d125761fc83fd12b92a2e1fc83f312ad2a26106820901f515761f9855c935f045c4d74a878112045c10d80ae87cb0fcc1f24a85862229d2541c61314c529ae511805c9363085c0c6428984a226c2077c28101de0a220a5c31b029527ee10d818c89030b8c24041f9820207e2298c1050a611976029865c8cab014c32a415982160562340c1bd13f50dce082868086430c841b94a2b820a29aa28ac2570a29102e15f840a867b0af419e4a27863228aa23dc32902860a8c03a424d86060b1a053c24d014d07b617a847a823304640f646af872e0f3a240c39707d61204531814f07a50fb61f68a268403081410086ae814b02942494635881a18d2540c3f7066929fe1fc83b494fb0fbc53dc397146116be01985ae94f326a40264a67837609e653a827914ed097e12f83d294170c3c5054543861e150a525c397076d275e08089d69437072c23e46d582021b5236bc5e904ea0ed4173846c862b0aec1cb83150b791aee1da830f0c56292a337c31d13cd16d618086ba8a870fcc198450d826a0c741f783970b69126e1898a0085270b74323425f8526143412f866f0a85125624d82f50929019e184806684b3133c36b422384b2286a0acc39d14ce05640304031805e00c411140e7800a039a2dac5b5079d29de0888060941b2834300424383de090c0f846c780521b1a53ac3f9066929ce0e380668913010c30c84890cb20b9c2414a718066191a537c64b076d29b6017812f00d9007600e82b705ad10de20684368b6b18ec2da806c94d70e7409480e880d704a40b085cf0b9a17142d5807100d60b8400680e694d3086c0c240d7810e035c0564a678216039a532ca23143d122619286190c2219642fa83d3079a049c1b3807505b60744215848894c70fac1f2c30f06690cde19983e5066d2986195804308660b5a52fc3110669289618c8a248cfb19f42a2421d830e06340b5821d098d28de1ce810501cd279e1cb85f50b560fbc1ae8135005a279a512c6030b5600cc512806d06ce28da52ec1bb00bd1aae1db86ab0c5d296e048834a939f273c0314a598222295e4e7806087830c141e04a558622227236bc24109d1011602286d694a70c0c1604a51804e017413c86c4949f037c1c94a4d804602b2525c617066109ee13d805c9493010c19282d4948f0c64512473b854a155a183c3070246019a053c0a70e7518e62e185ab063a18e2522c5a10c260cca521c49f143129060628024947f13d4279849c8e77139c10f4701862601c2224c3130665111e223844888ef0be4176849f08ed1b161868332889713d4279849283f71b144de81fa888f111c382844b0e75111e22684470e011cae01d804c88931bfc39584490e6128f61a68a389477115c18885bc947311b420b82c48a07152428143d5824e0d9c1ea4a37824e0f7a51ac48701cd28ce085839d01cd28c60898a1f139f273c1da4a2f872e0c3c1744a2d86fa0b52515c033059d28a608181bb00c128862d085ab14420172513c53d07a510262048062944b00cc1664109873a0422511c27906692886000806c943f009c089805c887312340cd84388a2b064c0d945138a26145417e4a1d803a062a4fdc029083a27ea50dc5070a850cbe187832f029e0f32037c3130666280c0374a1988ba11ea50bc51104a5285601481bd00bd284e000805c94230c441994a0f883a26e2506ca030d31282e1f5832e936715244d94403822227fc50043c188060f024eac9d50c85) (ReplayFast.packedGroup 6 0x40c46c42b98222043444b42998dea1bac22686f083ef0a640fb82b88afb202449c81b712150a7614e857d0571040643f87530fe604043f34753821e04143ef473f920a06e43fb473d927206e44854705821a2302381c73f105e06e43fe44458ea624120b4c1a902d10f8e1ad809306860e2a163c301058d05ae0b584c6830f0bac17683e282d305a40c342b795aa0b5419182b6888711142218441089a1c0a222c4430e7a111438249f385ba18043028a4693cf0b5456a83230c6927960948639160d119623282fc93b30d345294783821e270a224c31d0f050a4e01982dd08920a4a4dfc9bf06b9273609a875c8823104401246e786c2293a0c5c6630dce131c273818a82f3015c19589cc82e726ec030400782f2001c0b9484b920204d442544c3896e276225fc41102d910560b684c3097e105456c411f823e019a372c3a30dc910ee24c8493033610ea4eac301058127461b3831d02221e0a112ca3b044926f6019879888931814224490f95e6297a3e4c3ef14611ef60f186568f63124434a4207840e092c11d42f585e60bd4290479d8c6a2b523ccc54314060d723cbc35d14060f922cec3010b3904c601f804c806b04c401a41b1863e06c23c4c08913a914d61848534891301243de43698636122210ec36904391e0e4f3850d0b3e284a3c0c3a7027e13123bfc31d00a216ac2de801106b91df622b831b09091dee15d8ab28eeb042c18f81290caa167c5038001000a14c2281c3270a051dc652b85a7069a0e2451c43718c260dc4308476f898610a20bac1b902e91d9e07f83ba8ecb075428b476188421ac23aec31f13c91d6623984de8ea706ec487466b822627443354749837624d23a2c42f08ae0c5c242427d84fa061a39fc1b7037624aa359c139021226f44f546a7952204444e1862f000216a450340fb875603ea123c10d048e0f1a30bc3eb072e0ed4315861714c51a7e0418372881f0b0c16084e3081e10a234dc327093a125c2a484ac860f073418343718b8a16ac1b8469380b21aca29ac1cd0a6a290a343c1bb14ee169c2d283890c561a1c1738ace8d231a7c1614413823629ca0ccc199082610ea2e3c12913d5030e10d818a8147030c07680a30d4d16764e982c28acf042c02e44c5864e171a1adc347018a024a190c029037a1a0417180cc8503010c19282d684630c9c172422f80ae08ba078c3eb14f5012602480f103d62a6403e422f808610f2106c06900f907f601c8656830b159c2ce412385c229d207ac1c9162d01260fe80f5040e083408f8049015103d60fe8039041600b409180f5007a0612091c1fd0072082c016811b024606163b387970ee21e243ac8083061a14c2078c787162203c40c2422d8c261802105c0550d3506160c2875883fb015421e4185845e06140fe42098c26288430841fd845e08240818061062604a42cf85ab00da00b4116823101ca0514105820d050207f4349802485031a4421e4209845e0a041ad803304120c842d0803d0c261dec16e849a84130c4c07a80ff00c2167c2d085ab0c2601b41ae8127041229d4589435b845e06163ce81b5037a06143c04281845e0a042cf832100b203d407f805d00c200a40da869b030a1e0a190c77f142a1dbc0df8184841308241068ac6850316ac1898209041a0d6c036835d024e0a0419089e30ef90c8601f832086b700b421e80590ee10c8602c843c85031dd458687b0845f01ec58742258c22297a078cb110f0e08bc116822504622c5407887490eb2040c0948281036a01842cf85ab0c7227ac26287988503040c0c2878100521b4c02e87890b3e18e44f1879881e32c543c38b1116320d6c07882810ee20f1c2d08613024e082410680fd074e0c843ae8a630ec10c86189813515fa1f22140c1270412083439f8745026a03f41d3875281e32c3c58c80f10ee203d611682310412083407a89f3151103c61e385a10c2616942e8859f0b56043404a820b041208340928059038a03c407e82ed074e0c84140831300da00b40124321838a128450c85350aba101437c40f1838a016408683c70b4a17442d086130b3e16ac1168231029a03c4190876388ba0c9c3604321850227ac190878885030824103875d0ec60fe418886c502c21d94154853505010d6e5888b15163208b41188209041a1dc402c83a101fa049c0a68b1b163a1cfc3b183c70622168430986c506b61d9258ec22d045e0894118874906260f1c2cf85ab00da00b421e44c593c61e22190c4c5045e0c4c036802d06412c6e18286cc96331b8c3b34b178416081c212818a962b01ec3c34b13841208343bd8b0d0f9106160d68184962301e43c34b0f845e08b411282310e9109ee013827a8d37082c106869a961b0e9c07e4067839a019a585c0830a6126ee4dd87ca9613002c0088a3a960f17340af40fb8112099c07d4b058b520182581c68f086e0adc0c34b0187c60dec1f34aff827e01d24fec3a7027e27f21e0c52307750d6e1ad83c095fb0fe45324afb883a1f2a57cc39d020a19a257bc52715a5172e2e589d6925b00f4496463b8c260f922e5caa30b9618ea362c3fd0669191e36286050c8d2ae616e8ab895eb0b745284af38c5a1f2a578c45115df183430a47498e961d2411d4aed86220c3c41948fd822223f2575c45707792ba64a481bd120d15761fc855c95cf0fec4ca4ae58222))) (q (q (ReplayFast.packedGroup 6 0x27c1818412813f0b7404f412f872e0fac5378a6281a701e442c409f81a6027c53d40d381a6027c120859b0409034e04f820501a603dc0e1807710a503de20e83f90c0218642cc83e10c26175413a81a703720684351810f0c8a26dc50d81f5000e114c36b85290a4a116427682ad03fe0d3c4ed84e881a7189404fc07b013e034c07b8959006627c4097843503f21802097c8a50b5e230a07bc205013e034c4de830312b21b344ab40d3813e00cc102830d14021e643088603144e10ac03d86110b561a64019843503a2166c20781cc813f027c0e18204813f0c0c019843501a6256c01984d50862180430985d50b6e09d416b812f026627cc0378611086a1e6410289f1121603dc0dc809f114903de4db84550d42255a069c205023600cc21a846713e20bec0da80d3094e244407b810f072103de0d388aa81a70fe417d81b501ee18043098275006613542168431085627cc277836700de074430c859907c20b5c0978133024e18443cc846700a208144f882bb01a62a240d081a7083a00ac32281f508a6043c36b80170a4a0ab4266859681a70bec0da83f901a6043c4d5841713b21b5a069c88b111e0c9c1d389c8813f13bc2d5803300a20aec015841d002e076434585e101a6083c0d1862302ee004c27e809e834f0c3419986190b320f8430985d50372069a102c03d0397072c46c81cb00ee288442c41cb80f61ad40e586c907f2180430886030b56186430e88dd00ee211c01985af00da1e6434c8a27148e237c09388db03a210ac1b383270d360be41f3853b0a9223842938a18839b258c34d895e839707340e58205039a1804309830d05760e742f4887308aa17da0e6c1cd0d6b234c18683f91402184c273c5e90d6907360e686c91192139c03b884689cf180430886030c2609d401985af141a289c3cc88dd11be074421588db0372139c4db41cd8d920734102c077108e0fe402486010c2617a402a80330b5e1e6446f877311b6117410246c98c02184c2f483f90d6b276455345f78d9216d421280ff069a1ad43ef445b8bee116a120c07710b9069e20e81a1000e114c0fa84cf0482085415781a6951326dc273893a94f701dc42c462580ee21322f1ca010c2216ac036806f0f3229b409984fd03b2178c312424d864e0932232c32708c90e961d282fc94e70ca457f49b3894626ca52ec1d103f9293e248858e949b0e9c1ee4a45839e1c3250cc2af0ae127de1738668927f097c47fc10f0fc10a3620b828c84bf037c044811709fd03a615d830d07f20cd430983970c36174c30885f50b8a041449f812d01d22a9412f42cb89da13bc165486d80f221ba020c049008221b22dfcac3059907e630885ab0c2617140338077023621c447f803303f103562df80d490e7014c4fb44a5843629a41b080df1499071625081c485eb099c17a447d8602129455682c2838b07142978a188393071438540c38392030c23e486d90e621b2521c3290dc921b6024886d03f926be1d389ae845b168411646458c02107455b44e788aa1a6a1e0c64508b5081635d820487231c2c03286f0849b15242494205849a0d3418482fb08fa03fc1e042038726192c1c840178406081400b421f89ce092c10f465f832a142230fc0590756187a325c4e30cbd048e1ce8538822b29941708a3081ef149c529834d01ee11bc17182e7066a192c1d940f78c9e0e24315861902460eca054c089022a03dc3c4814d017e09b40544a0380660c6429880050da515b650189cc888f15b403e444388861a542234a1b883a2bc430044d5861a135430044d989b20d7c162426b820609aa345c31914da27ac34c81330d1516462c8859488db0b5c4f98a0d01720a54345403188ae00c42364605822228e226ac605059d08fe26a823e8f0b01243c2459b8236019a11fc23f0b351f7e1848a1a856f00fc15b429d86461f7a12ac2550539011e19180468d8b0c443624a4187b2101251dc1270d9d28e609a86ce83ef09440fb4a238daa05540844a2182520b5a50bc3f90a6d284e1b88a7488cb0e9423246e586021b920bec17d004926fe31681aa881f0bbc20744938336142424945c18d76140e18082c286a7077c2814339937e0f1a0e3c1c705f502de19c80b70b820d4a127c58b049d241652280608337124c0cd84988e7f0664012453786260dc419a44458982111440644c1888a1cfa0b5c3f709821a8a061c52f0a6e16d4212835902d6030a398c3130e6115a639a87370ad21c823efc4330a391ea651186c68b23122c2c84763944629723b0c5ab08ae16f400889ca85a713dc27a82d28ea706dc06646cb8942286235dc3a30ec5030e0e480c289370e5c29386ca8387046c0e182fa80db0c4c0368a03093519f61cb867c8c8f0fac1cb86ba8acb115c340443585ba191a16bc9eb140618020d8c9ab0ec2294a023c047086a0b5a018c1d50c92194c1c480310c1617ac30c81b103e2159452f414586ea0512375c3010b3a0d6416042e5864e127c172467d80a22b5a2bac575142d142e12a8020899b133419c8630877f0efc20240cb8196290205bc0b701a90f2e3a7820b0f510a361a682c484870fbc35740318622115c324860b159a194c2f585ab03aa06c44e5807103e2090c1468b09079600c4285867c8c5b01243c744c18c5a0cd2064c3db054a032412984c106f11b9621186e4889b) (ReplayFast.packedGroup 6 0x3a0a6c1110e0901b60df806c824306b40df84a4818700f40e4800b00de0b7406180ff021a121c075c21b01630d8406f80b08187072406180eb113503de07d8671150d03ae0e4825f0016256407588dc8187294400540bf8b6a0d941ac845f0602109406140b981f619c2057c3a105fe06fc08e84790d2e03e421080230122099c0c5406d94d2048410d80ae801700f400540418f12053405f8aa0801701040058033013e10d44074041813e202400582dd061a28043088603148e0d9c2d5869903a2289c30c861d0c2609d42f4803300da0fe404f81c90f32202c215812703ae14ec2a4880d01422042007c9fb150e03ec370400b813e1f4c04f880900f2027c40182dd061a280430c865900160ca403c8039013e003c0e484a7034602e4020810f0de2049409f807503a21d1440740b980f2129c16e830d1402184c2f483f90072015c037809f01be0d8402682c50e4e067c4d684010172022441d8af90fe9010604f87e0801f0c3416e8a010c22180c30c861d0c2617a41fc8079001601bc0b7809f01ee1d1c02087e1021e05c440885730cd20e6c27d800e82e310043c081250ddd003e23382cb04ea0b9c1cc839d032205c42168419059e003c20541918a52106c235417188fe0f142f784b30c6217b42fe867b042609840b88559080215242a0872882e312b4378871b04de1c52020c039127a03740d4874b008103de1fc804902e2025408780f682e300e435e87550fd224f406e81a9008103de03c86bd02e2049437780f70de105c63aa8079007204fc3c081fd0f7a20e425681e1055e1c7c4d481f70099002e04f800b101503a60d282ad03e900de52e81f080170b742a18191013e184c30c86150c360f842e981711012027c3e9809f00f2200c04f806f07e617a43a380e903b200dc3f0810f00161494525403781be00e402b8361009a0b144d680890fdd002e16e83f3072e08142f480350016135421684310399002e2f482bb001600dc51784590399081627584ef065d07660d282ad03e607440fe81270fde24fc0b041cd872e0fcc0878a7f06a20d3c04c868483931af40374191813e05c40e6880e82e3027c03786bd101905461f58ad0828f11841d240f7880212b2050c5270ade15c421f815113ee11aa037c06f0322027c3fb406f80de028407b81470a06107c4ea8301094200cc02482dd141a13540e8842b092a072427981b50d6214443654147814201a404f807c81ef028401984350322027c40740a1840a0ebc037804903220b7404f830d01420c0407b814700f21d043eb86a90b821b3408081250d11051e18089d5069a0fe419886130bd201f40bc8147136903de4ea834d0c8e03dc0a3c3010d520ebc024832b0202043c3a1869281ef0c04354810f0f9d02860a3820500de01240c882dd013e0b2428189d5082e10dc1aa8171085e2844050861900f211f42cc87dd07ee03da0b8c7db0eae20cc02b8a42814301bc4ea834d0a06105c18086a9040a064416e809f085e10d4508872d00020034309861908ea11cc2db85990e121cbc55c80f702e20ec40d080a10fc5051e102806f06020b7450586190b320fac0c8809f05921aa428189d5082e10dc1a6864701ee043c3f540f785ba10bc21a8ab90e4a00b40cf814680df01bc07b41d7864e0f9c17c849c8347027c40640f7813e064440640b9859211fc21784a70e5a1a3c37f406f840a093c120803305ba01bc07b841d0c02184c0eb86110c06289c21882d7052a07642f0862309b627cc05c84ef00a216ac30c85990baa17a418682bb07f22b7c2f1836b09620e6423682e90766068c293846908a6096400341d78c02184430186190cb2184c13a82dd061a10bc5388457086a07345698af70e8a120c01b8525052e151432d81d6849f081407b8191013e200a07bc2dd01ed09060c8809f00f21f4a102c191013e07a601e8808839b180430886030c32196416e830d085e115c21a86c309060f24584419183d206440e686010c26168450f80791102213412f8a03119107a60c8803d1215073610281e90322027c30086130b42287c0e688830dc611120e6c6010c26168450f8191039a06ec07582410dc62202120c88d0443097c46840eb8c02184c2e285a105ba0c3415d810b073a21cc2b38001000a135451980eb085a143c14883c083d307a4102c205013e00f42be4205839a0644496819105ba0c3401e8601019a24143088001004e03fc30184d511120b3421580df06c213fc37186a906ce0e3c05889f5081e0bac1c68515049e125a0f4c30d04f1064618682dd040a07340c881e9007a0b741908049005207341868403044201e4437875f038b27541808355058607144e9422180f221c20f4c03d061a0b7410283210052073402481e908061e8c4bc897b06021aa42e088a512ee04341f9827a840b00a43a941f9854a1ef20c8c2dd00661e640148321009e0c3415d8601141a27cc26a8611032213bc21685ab002e1a2c536822103b217842ef862306d612bc19d85f30b7907360e682dd1422184c2d08435000201740818a07007a2b6c12f88ce839b0b7450886130b4210d4000805d0206281c1e3829306421b1c0e68079007a21b43718842839b00f4473825f1149072e5178a828387001c4dc820f02ca059c22d41a787f20444535417788ba0b92099ca651119027e01e82dd0396)) (q (ReplayFast.packedGroup 6 0xdec289851b0b19041e0838a90810705dc00c80a502e201e402b878712de239418082c104260d344b886e306e6020c4514177803205dc0b8416d82e2006454a80a5007201e4195805708ba1d3c18082c1058607dc3608a4906fe0d544e98047009a1b8c289851f0366087c12881250505006600c8943014b05c403b80a502e205b401e80490656015c22e8177038a1ff4467830105821b041098361072a24a44d18888838b015c0bb89e3038a04441fc830105820d341b08617022a222a0e2c0490fda0c041608213020a0d3430b87fe82ef0cac22e821082db0064052890682171b9428140a582e201dc0bb8171021602940e280390c820ddc1b78047053a278c03c80570a2e074431f8149044e06cc0b68add012600920e2c10b02e202940bb802900f20cac02b845d038a0c3c1f98a6b007a09aa0e2c9e306020b04360803d0dc60d341ca8977114e0fe451841778216278c0b880a5021605dc01e882d0fe60c3c1f98a4906ce1b8c2e587e682ef0ebc01c80790656015c22e8301058214743608a49069a011c1a083ad06fe1b8c516837b06ee144c0988101036609440bb4143869a185a085c171038a006403c880500ae083c01c814300920cac02b845d0a2e07440fe8a3f0282042c281420f80921e7c2e041c5803205c40528805038a1b1c2d0861307ca251a0e2c80500f225a4471839f025a14e437188a0824300f44b340a5814a117418086a0814b05c4195845d04220064024832b08ba0714052851703a228fc34940a5838a0684052804900f20cac02b845d0e9a207440d83010d82062c53182c70242184c30c834d0bd20f840a88a9b0a4611dc41141c5809201e4195879f0d2505c601e8170838303fc0334171838207141058170838b083c3c781c48423016401f8301087a0844360421b8b9e17342e285ab1469083e10783070382083c024817188ba0c2402a868d064608440b8821386460b4c2e0417188ba0c2402a868d064600fc320804713e20ddc0b8421185860b4c2dd420f80920712102c9c1034507160e0832305a6071403e41f78602062c16141d7826a091a0c2c1851501070e3d78a170eed070600c89430386006442a890703ae14d42cd830712ba07020f8c31312ce284c47141d786260484402827903a700f44a241c38c5a00643c581c48383251429b88d482430484402418f821e185a0bcc3e10d6d05de2c8832308ba185c41a818f02e21a32090c1b71269042e180845d03161aec0a440c386aa275201dc03b011e009205ac39d0216273a052c305074205e204fc029004e221a00cc03d03e21b8c052809f016a074c0e084a10c5a00cc18c800b038621fc090802900ba167c2d5869903a20c0422e800b0592280c0618779064e05dc24b88fb0586170432f80188387029404f80b503a6070418080330632002c36681c306720c04366800b129d070e4438ae5116e00a451c40b5838602d2090c121110d070e005807b100d030e019800b06ba171c47a409f8186002c052809f0dc6228a04fc301014a002c4318179072a027c16481c307f6250424f81d683a7002c49b41c39462041e1a689d4816b002c49b80a58016253418086a9016a041c2cd800b0f261e3c05281f682432c2c46640b5820e048435e847f060200cc18c805108ce002c15d81c90f1a1e4c3c8878f1212140c35481a100521b1c4ea8417083e22542d3859f0b460d344dc86b1022617642d585b9002614143678699013a074c05a8007041e08444dc816702ca070c2cb85bd073218c20fbc00b112a235c359894e83e3002c4a641d9855e0fec39041d78a0627541aa81d6820f041c00582c90a0627541aa885703af0c0422e832b02f22a6422584930a360e8c2dd83ac839b152c1958057092e08c403a8aaf0e7d041e04f800b0d7a215c00581c90656117402b86c1072a1b8c24f862d13aa0d340e687b7116a1a4c2e088f3132a04b408341cd839a068436385a707c22a6c4aa41cd924e221c1fd8a30839306dc484413b827604f40b4867f010226c20d2c2370125068e02c80890049062e02c85bb05f905c620a80250692024a061c0790185048600588068187002c42b40a580aa1702050c2330a12029204fc00b153a215a037c059011218b40df821b01ee2b2c2108a1c801f0d1c1bc400b80de027c050800b021a003a04fc09f0142002c03c810d107902be1b082c481430284037c06f0242027a050c0c300162bd4007c00f0c02186430e861304ea17a401982dd09aa10ac50681d113e60d9c16b8129024e18443cc8293013e18b403781ad113a226443c876903ae0e9c1938a25136602bc29d83e9113e028444b40c3813e01e40058af51079027e061806f0436027c07f80b0813f030c04f80df00fa0d8401c82c5009a105c0cf800b061a0b7430086130c3218442d085990c060174229800109f216fa075c0ff01d5033613285208187030c0058111021a00f444b40c38186002c01e80cd15ea2292066c0c3045a002c50f88908187003c186800b05ba06ec482406d93ba26a2007c00b00de01240e480cd035a030c0c5806d001d030e06680790392030c0058171007a0a4c0d140cd85ba0724061847f094e01bc005830d059210bc21a8001019a06d4581872c83472114089886e8317030c0b8c00b05ba10d4508800113fd01b60d6836300d9003e08888fd0f9a) (ReplayFast.packedGroup 6 0x1922022c03d0089024601f832514920a04516837f06ee0a6c2ca828902610116022834d037602bc043894c808b00d401f82c105d60b541bb80af058a147420682d309760bbc03e804515ba037c31a819502ee07dc0d986bf040e137c12886e7015a1014557858f0f6218fa022c895007e0b04175851d058a105c25d81bb059204342f283bd0b4e167c22b83e10b8603a44eb8091008a254a048c40d08521984264808b05be0b1a045c6070c1202f433684e90e1e1bd4138825c806b00d41a6803d015e0a2c4a68807010f0e5c08883ef14ad00d601a807c807700cc19c403585820bbc17682f105d60b1401e80af153200e401a84270842003c04380a10896124c4a6808b092e07844d4804d035e26b40bd803b0482131c1c785470041022e284873f0cbe1ec411b822903fa052404c8091098e151c415802102220a62043c417086e02aa007c93d01be03740d489ad030605ec0458241010e003c1c7840509e2161c2bd84c7019a08ea055c0ab12a60a2c22b82fd05ca1f2a055c825116a26640dd810d15d500d601c8a9905820bbc17882eb058a130c01a80a10896124c12980ab03fa125c0cc85090e7e1984063822904822a7c0a4838b0132160c0e7827f039a27b2055c03903c226a425f804d004a1454120838e81331cfc3d880ed03f900d601c82c105d60b1420b803d086e0bfc01a893d01be02c4055824b036608cc0c98aaf088d00d617c839701ea0ba44148925130a1f043e188bb059a29dc1f782d70cd60d441a785a70b4616940b281670a4a18c41f080350ba203a404c859685d303d422b87cb05d20b9632482e502262b9217fc2c5086e03d420b803d01fe0be44a982fd88ae1f2c3248653160a0b9217cc91f104a15944cc42e981ea115c3e586490ca616a4172809f00c50b9640c842f0db60c5216ec31b0bea182c1e786790ef90b6e4a180330f062252167c01313710b364cc8a7d11750b2e16082c505d6198428e428b8376201a10fc4d309961c62053c0a7043e013213bc1cf0e1d097637a871d04ee09741458722858f073c38540238046090207ac1b903761fea057c93b12be253c07a80ae855b26ac5298281081a1a7207ac03d059a2a2c07a41a58cc600fc27186410c3e08fa07ac03f14a60d544d583030d52015407a8413047e0adc56a8641004a069435c423f807e0dfc1ad89ad026103d64d5841706061a4414e8961121e06e448640af92be253c01e82ad01ea01f401e823f058e202c140803d009206ec05783e9041e0b3c22b82db05960b1420b863502e62b7408688be859729241bb8a95007a0d841bf837d117e04c4086802705950b6e14083f9015d0b2e04084090a460a6a057c1bb007a0b2c4fc89a10ec6243c0138417015e22fa165c1bb04f20b8417182db058a044420b8635077a2b7452a423f847e0b3c2b282ca859f0fe44d0423f847e06e43d48833083a243a11fc2e30d022bb207ac07d129e00f415683230a3a10ac14e804903ee08fc07a82ce83ef00fc320837706de0c8c169804506be0dfc307813102ee0202022c32305a6011c16082c505de07dc0bb804485b70d3452c423f8ffe0a4c49440f5929e00f415683230a3a10ac01f864106de0b4c14e8047009205bc207817702da08b44d4819f04ae08f4128823f1016012428b87a903a20fa41078499072603d42c8423f883a06e417082e3065a26dc340864d0c9e194c41685d70c1a174431585eb000e113c0f784cf04b20744333863f09ae049c10a810f14fe08fc0af42d78376068450742cf82de068420e869108a22bbc19b42cd8016251a127c51306f6163428c824f05f90b2e1fc882c858f24c449487ff0622299a156c00b13122074149c3f90376044453b82790b4e0b841718389147a295a148c91d10421ea44b640c381861672108c5590e6e09bc108855b05221cd2137c559052508462ac826f04210a8654a87b4852f27141b6429580f6203a041c325008614f418783f10c22020c1b485f503a210ac31f83d505b50a4e39c8ab10bb609be1378568829704441044083864a010c1f8831b0a7a186430883690cb217d4215814b05b60b9c041429189b2142a143c5630e0d09ee39a84410e6509be2ab8551044e12dc01041018206279207ac4f3020102fe07a80be84d713dc325426180a21d820bfc4670981035e00c869a801f0e3406b800f0159022e045835702fe02b2124c9c7049100ee0d7817b007602020f8c96503e22182124c72b009a0924328424f89e6146c263834506820e3a120c3470463032c1bc40198d7a0062107c20f07fa0fd4573416d864600fc0b6804714f107de1138229007e12ec178832302da07da116c323008e0b4c022421386ce112206cc3f701b103461f980d084231ce439b855f0e41011602289e90475083e2ae895483ef26a4191803f02da0134320817b019602020e2c35b004905de1918107155505c609e87bc82db13dc5494107854a0a8424c410189c227ba052c287050a09244f6408386ce0f3200cc17100ee00f400c80a502e2015c0b6817701061e1448f88cd073a084c4ea86e312420d343e4888681071b8c0b68083036e00a40bb8019014a040403185a70b3e16941f085c30c56041c4f181c503422a6a083c107152d07160b88019152a029401c832b00ae11743dc899d06020b0c3608a4913aa127c20f864b145a)))) (q (q (q (ReplayFast.packedGroup 6 0x20c36241c58cc608720d7c8170106204a0d2c5ab026a06940b341a98252048a004c04f062208940048a6a834b1204380418b85a6062a0a7c14f0305062e18084230315066648686bd12bd062e22f818a832b00644a44183861e0fac35741818016252a0bfc00b10a905de435801910d105d622b839d0622297c11286130c220afc15e85e90cba0edc4f085290a4a1ba20b3c3970efd058e3088a8482870c4457e40418082190a09bc47108de105c17385f1058904c62f4827509360a343514045861e0112097c9e310b5045625680190955022e0058821131a022c08a88b281e3002c4a240af86260c3c3eb4099850e1c4200ec2d5003a0712045c00b0f6a02fc1484045862621d2007c00f006202bc022803d12e625e418186a914a622a41a6818e808b00f4018800f12e62054005896b015e25e43168941008a23ac09681231152026403e4045902a002c4b5803f12f204441cb83f3061e097c45483c7004e03c42cf85a10d560d341a885f50c260b0417582d506ce090c1e681370a0e14ac3398a850445003e022800f00622504098812f0606022c1564045807a00c4098814310ca00c4068800f015e002c4b389ab082e1e8c022897b07ca1e5c22b890f0c22004454781b511ce046c17d4143815e00c4007813106061aa4529834d0286063c41f4143806204c4097800f015e00c4529834d031e0c0c354876b008a050a0a8c3670265050e3cb801100a2058c0e54133807e1902097c00b1269003e0188803015e00c44a08131061e18b403e80570072003c01e80d10132000c452810d004e29aa04cca4906ee0a0454a86a906c2097c56e809905de0b140ca82cb0c6a024c2a581b302920ad4527863e800704441f9830f04f229ac09784690005003e187800b007a259c0078afd1141003e01e89670c5a1aa41b0825f127a0bb417782c511c6067c20b812d0266003c4894133837a0b3c0ac4131806224da08cc4f505b103763688224814f02040b6407187e615b452f40358b5a01c2018c0a7006200d40058948814f00c4057803501ba00f4055830305820b0c08c8691081a029c56a411986060b041a681c701fe185c4ac40dd807a00c401a80af023201f44178a630c2217d430c83e107e60c3c0588131088a0372098c281091204c40fb87e90d2a043c0a182c4823300d40188489015e0c3c08c83f307ca1ea4309892b0b420f1c4608131813201f208cc035006202bc244807d14c618442fa83eb061e1ea45248367023203d455182208233026407240f5826624aa072c80d12b2299444d40ab87d62562018c03d006202ac01a80af0606294c354834d00162514066c18f112500c601e8030814f0dec1be827b0e4d00c60558035015e0c3c1f983350c2217d430985e906060b0c20b82c109c60d3403b803f00aa03342148407053a103420886a900622b5403f80a7072e05441b3837b06fa1c5c10f8525079a0cf439a81ff04b213ac4ed40cd87e60c3c19a86110b560c0c354830305820d341618077007e01540e3841301fe08fc30b864110b227344ad4003800600240e5403190b21e5439e803112b502ae01a80ab017a01f401e80e5019a02ac01a80af061e29241b383f3066a18442fa861907c2184c13a87030ffa0c9406e8447024e0f3c17389b681cb01f4057803507d603341878a630c3218441f085f5016205fc06eca4903a207bc0cf813107062912066c0ab006a02bc0f4807d072e0fac524828106ce10ac531861105ba203c02481f6815700d4057830f0376002c06e80ab07e60f9413c87a90ec6184c48d8005004e171456288850232232a055c07d007a0a04057803501ba06ec066803f0c76168436380610156040c10288ce81bb00d400581bb015e0c3c06e83f307ca09e43b18613004e1684030803d01d622ba06ec07d006a02bc066830f07e61d8c0138049007a026444b40cd83760c3c13c40c7834210740ba40bd80162012058ca49157a18fa055c6c70bca2222045c05705860b04213808a814700fc1a1833f056e0092007c421084e003a04cc281007e24f40fb83610c6a0b1201ac03512a1022e54a822f0115024e5248a6106de14b2048c4b90edd022e192804314920a04516837b06fe10341278202808b0c0c160835513e20b0c1058055053a06943484035806a0c0c02282c106aa27c401f8055015e022c17d80910262036c1bf82b7004a046c0494091806a0c0c02282c3007e279c01a8303008a0b0c4f882fb05820154057837d0122046c11f409186060b041618077007e01543488857081a104409a80a30dee1bf422086fa81170c0c160835513e20b0c01f805500ca022c09880db06fe0adc56a8025081a024c2098690811706d44f8803d06060b041618077033e0604348829d081a2b5428e837b0616215c09a855503aa22ec4cc810f07de1bca022c0af006a294c03b803d069a27c44a682db10ad00d602280af006a00f4415808b00fa20941a683610fca043c356862706aa0fbc1cb87510e9e2924140836706f610ac04882dd10520a74296408b851601f401a803f05820bac16a837706ce0b1428e840d0856105c1778045015e00f441283ef072e20ac3a782c9013220a40fb81770ff610a433084df02da08b40d084c9047a09442c7853b092218fc093814907a2039431b825f0b321f94228810f01160b7a04cc7cb05ba) (ReplayFast.packedGroup 6 0x1bc4f1807b00ce0fe40048079015e0c8c19a80710c21020e0938183101501c6337880a80cf01ec0f4401d89b2025a004c03d001600244a2800b003a01dc004808300e2007415083011532015c033830b0bf2051c06140678106002400e807900e20fe40334083801601c4004801d00f225b44c9829300ee2082038c00b001200740388083062201e413c8749129101c6004801d00ee201200ec00901e20074004818080cf022c0e68290803b0074004807107f20c44033800b10c21d6c04e87a915fa213c05f8840813b1f5452f859b0c26139c42440678622002c53a86110b56019c05e8afd034e000401489cb12261e7c05f88a080cf002c50b811f0b36019c07f887b013a1af4465409d8056002c18881f114ea075430986190c2206842db83e10b5607cc3ae89cb02a600344ec809c80e30074004800b00e2020e0a186e3112501c6004806f80f602f2016c0c30d2614bc17a401d8012002c4a5800b003a0fe4004831100de25ac4348a5f00e207541b886130c3218444c788ef0b4216dc1f085ab0eba272c093802d00020034503881f141222c40878a53069a02740678153009a067c0f9406f8622002c00e83f90012297c22b86130c32184413a85c50cb22b34037830301062184021884f038e104c07f812b1091020e1fc8a5f06060c4400583710106104c46a408387f2297c309827506220dc4005890715f606d417d811b11a901be00e83110016002405e874904f1007600e8009001621ac4c9806f00f62082037c00b001201bc001899080df0024088831300160fe419a8a1714ca082447889af1165007603d80090016007442a831107f2002c50b80bd14ca01963c588d500de224a00ec31107f20cd430985a10016011400e87f8808b2ba413c401d9292285440240098092019400e8045001203844f180450106255c03888588107020c022893880cb011404189e3001226944cf820313c6020c0228009134a25e44cf886f139a129c2d5800f0c221b12022c049008a0fe4032805b0106278c00481f7034e299453a8005005201f430984a70bd21714007895f15222b140e5834d120624cc54388c680cb01240548045803a0fe44ea834d13c6011404183350c2617a45538301058601f405580ad00ca11d417d80ff0c2e166c46d406583820eec379852300ca07b2056c3010586275401f838706f61e7402640a98012258c4f18083001202a403b84a7015a20c2054c08303ce278c00481f707f2020c19a807d0c26294c25385e9069a003c5538559080a1c4c05582f301a203fc08782fb01a602a4059884b0df1034e42281d51151034630b86f302362402055ca53135600fc28e82d50c6a0802041c0d1010601e44f18045009202ac0698957026a0f9401f811904120434081889701b22362055c0d1010601e44f180450012267c055886f026a0cd410488fd04be0532068c16b0107278c004808301a201e407a89d5069a217c353896081eb044401f8877134e1a9c1a682c105d6084c16a40d981f61baa068c08300f2278c02280d113aa1af41a680d90222069c30b802910a103664ea834d0d4e1af40d380291219034603c89e30012217403c804514ea18440d2895e81730fe40d3802901e9020e03d8009010620dc371807b0012020c41b89d5069a278c419818f0fd5020e4f1807b00f20024024803f0232020c4ea8301069a0b0c20f80d10fae185c08781050f9e02e43e840d1950a18440d2880a810701e441887d9034a058a004c08313c6011406c84670012034419a86130bd209d403e84a7001e04042ac897b12ee2194202853d026a1be439d87388203119c253800f14a60d34080849b12fd040623389ab094e105c57b800e801300244ad800900f6278c041803f0232062c36e80cf1012255c1f983e50c26168442c83c70202225c03788d88317062c00485651215062e004816b80f62022004c9e300120a5400189608013020c4f18045031605ac01f81190222000c1fc8afd00120e7446d806f1131062e4f1816b000604ec0de890c82d7020c4f1804514ea184403d880b034a1f4a09dca770b42184c1fc833505c20b8c0ff40dd938223240d1888081070364233803f023201e403b82810856278c0c584a701a20cd400781af010625fc001897a810701e406883350c26168450a804f08ce003c2ac84050c32196413a804908ae020c24280dd12ee24540e8839d14ee2bdc31f88e9036a105c09d40d983d607f403e81eb03fa05ac4f1804508ce26ac2538417001e156406c8405066a184c13a8ad30a4608420b5c1fd03d605ac03e42058ab2003a0b5c9e303fa01140f584671356294c20b834d094e003c06c895b02d6149c54081b50c260bec2f4876684030dfc02641fd80ee278c0fe82e105c62bb44fc81bb07f207fa0fec07713c607f40dd89e300ee07ac0fe846704f208044ab8203839605d2100c9e300ee07f413c895a83fb2024140842b07f20cd430c86110cb217d44078457090a07f440541ff94ee04443b84175894e003a095c31108ae014c100817502561952021c1b9136d0076524836f0dc60c04021832500ae007416141fd83a202c20c5c311061e25fa070c9590032256a00ec18b003902b60e5800e81130d8436c808901c20b1405684e5085103861b080e083ef0c4455f411989ee0462055c0ab133d07361a685b48397)) (q (ReplayFast.packedGroup 6 0x6660d0807c832b27ac057418f89ba277a0c0c1050222053a08bc1290301024e54a80928083045c02040678416019a018c1eb0061008e1d48a5a803f007c011418b863e09820c2c1bb0261060e26e8af6830304d405c409f83aa18f42d987448007000c04f417f80062a320bbc003039105be00183ca82d7000c3bc416580061efa0b1c0030f55054e00187a6829f000c3f8414d80061f1a0a5c0030f89051e00187ba8287000c491413b8006260a098c00312a104be001899a825b000c45c412b800625ca090c00312e90466001896e8203000c3d040ff8006209207dc003132d03de001899481eb000c41340f180062252075c003116d03a600188ba81cb000c45a40e1800622f206fc0030ed9037600188a281b3000c4b840d380061e4a068c00310f9033600188d6818f000c47b40bf800623e205ec003119902e600188f48167000c47940b1800623ea057c00311d902b600188e48157000c49b40a38006253204ec0031285026e001894e812f000c4aa408b8006215a044c00312a5020e00188ac80fb000c48c407180062062037c0031301019600189648093000c3d640478006261a022c0031241010e0018908807f000c48f402b8006221a005c0031249002629e826e800f201c001c00b0056002400c803f000e00e4032864106ce298408c806f00060124021812d01ee2372015c009003200ac02d806f07f20ebc001800b061e0392005c07d000e05bc0018198800f001c01f803900ca0024320801900fa0ddc530832b0a3a0464023806f075e002c022804915ba037c1b081b304ae0e4c1138089080a05242ac863f091a00c2003c06f07f201941d78009003201f4005803f0056000c05c82e1061e231449783c7146206dc0d085170b4e0d340e885d9058a18fc20b8127000e026c123406f8012000c037400b807e00e4022802b001601f40018049001200643d2896b12fa190401e830f14c20d9c4bc81a700862bf4014812d1152245c07b88ea807f0114045802b80fa000c04b80450092002400c803f075e020c01580390656027432081190a3a01dc1b3883100860c3c1f281270c3218fc55583e103a21234038800f0ab20abc0c2840503e606d40ec819f049101c640081a1088a07ba015c00b00e200aa041c81500ee219a03ec9e300cb002c0048003032900fe00180090032002c032803f00e3000c04b80490012006423f87d900ce05da032c00300120064015803f807a01dc417402b8006025c004847f00ca05da001c02b00060a4c01f802b000606ec01e8071061e0fcc1f287630c26009c2d0806101d6225a038c0ad007a255a01fc00300560a4c01f4043829e298a01fc03d121600ac00181bb001202b4038803d0646147421586c70b4e0e241f085990342107401f81f5089e11c41f4855d055213e4291859080070114056802b0006011401e89388007000c49d403f8d020b8c3d4402b80e201f403b803f001219041b38119009200ac05580ad008618442fa8377014e020c3de404380fa01dc05683e5101500ae03880ab01460024191851d0856025c23f80430c26186413a85d507c2166405781b9034210740748a9b03ea07bc2388007089e0aac29482590cca199c2ee84d703b608540b2802b018d02be30885f50c260114038807d00ee02ac05683f900120c8c28e80190ffe0c3c058848d088a04c40074043808a01c403e8077015602b41fc80a300120c8c28e8433085600641f28a750ffe0b8417181b90342107402185e70c9a193c32980310bae18342e8862b0bd610e4003844f01d218fc12c84cf024e199c26b8215021e2aa41da40ad93c601c2055c07d007a02a603b8808814701f403b8045100501f603e8071813a028c14980708147028c022809d00161d2409d40a3808a002c090409d817a01dc0bf809780d2025c03ec065008a0024024807d00cf0c8c28e8433007e04640338640812f011410680970012006400587b300920c0c01e89f114a626ac4c588b1069a138c1aa810f0c2e183c4c786a1142e23ba04bc069008a022c004809706461474219806900ca00fc08c864100920274033c055060626ac5298427014609ac30f8066813b01a4022807c812f01a405e8071013a27c4529834d012e002c0668946812f0ebc1818055001601240048465012e104c0e181b0812f0c4c1fc83350c2609d450b83030016002404b8906813b0ebc005804513e2294c450834d021e027430b8968813b294c1aa89ab09c601143cf83030092002436f81f0812f235435084550085022e02d807c80cf27c411f406580120c8c28e8433008a0064348830300f901160048019008a01e4032885c808b011401f80090c820d9c19180670116044422480450012019400c8ac081170194004806f803200f44ac4065808a01bc03c806700ca000c097406f812e01960458065037e06b403383130012011401f8641023218b4037836f03be0ac40e2854d04ca0a9c1fc812702960cd2045c079008a00fc033805b00ca1b7406781ad007a278c49e89571516075c44b406580ca019c09d806506260024022803f0646147403381bd142e2bf406e4065808a00f4033890b005206f40458730808b01e40bf806700120064189800b00e2011457e8a1700c9025e03c803d10b1022e4f18a8a80df0ddc03740718016074a037c1ab02d9019e03d80790fa6) (ReplayFast.packedGroup 6 0x19da017c9d5002a00f4018838d07260b2c1bc401d8002006c03c8a9914a627540e782c5054a005401e8039009a24f407189ed003a05240178031071600d42ac800f0aee16040774035854a155c0b680c88063000403c84050afe0812017c00100f2073c152857504aa03ba00ec2a5000201e409f83d907b609a4092838b04aa09fa00dc001007201e400e8a530582275417582ed00ea00bc00d8193009a00c41ef8385094e110a018c001003a0b04017803905d601d452982c513aa006c0c9804d006208cc20084c30aa500c617682eb04e6061a00dc00100f20bac01c807505da2ad40f282a3030e0f9c1c084010952025c22281cf0132006a017c00100f200f400e8a5313aa11140e784a7000201e4018401d858a000403b80790032073c22280010072007454c804d000200e432b81e10f7a00644d484b5097a10a200ec0010072195c0f08019007a01e402582c50d7e024400e802f0063003c2ac8405041e1c32017c38f05820bbc1628001065600e41c985ff07ae124a00ec2c105da000401c8657002a01e408a848d050213145644015802a08dc115800100f200e406d81b3009900560008a99007201e402b85b5002a129c06d804d006a0e341c7801d0ab210040074015800200540a0802f006100d606080c5047208d411582c5135a1caa018c0db06ea0e3a017c22b09b20dd42998020802b036c00a85b50456000401c807900ae0b1426c804d004205ec2ac80cb001e162c1c6401585820bb40008a9900ae08e411a822b058a036c00a822d071e1cac0bd82308037111413b40018002022a002ca07000a00a405e82190089002623f83c507ea002200bc0fb037602a2000c03d0002028a00ac08f069500460c189de8003005c03d803f008e000400a80690022010c02084128023026c0558011072e00c2008c02f0261000600880490002026a008c03f0156115c0ea831f00220332000c0cd000200bc1e2803f015627342d8819d063e04e400d8174805f047c00ac015007e02ac0ea800100d200bc08d81e70b3604b408786ec805f0054024803f0156075418f802f02fe045c3ae85ad0b6217140ce803501a203ac0fd8a2b07de02144f2806b07a60914155853f0ad6035201ac0150092045c0bf86a5019900c60dc803f08ce00040c586490f36129c018401581e200540878069000202ac01f81d508ce079c066811b0dd90056055803f08ae075418f8011806a004400a8530808f011c00b807b0092027c05540498262005c1d7811f01e2278c2cd81a70139011e4f1809c806b04a44398034802f001c0008089002e1b8c0988457007a028c3ba825f019900ce0c280aa805b281c030800303761af40964017802e03c200dc39707d9005e00b86bd007a006c019801713aa0d3405186a7013a278c04d401b808600f401f810d063e005c01380d30c5a028c50f81a90c0a1d9436785a3019a026c09385b90a0616ec4ea834d018602ac133802d01fa02342a7801b00fe26fc341804c802f04c401f80670226009c1e385a70b3e16941c486590c56115c0b3809b13c6027418f8457159a06442d58a6d02ce180c02882bb006610bc3bd89eb002e120c16883990736049c29d836706d60bdc31084010c62025c20c819a807f0004044403b805206f420e89bb00c500be0878104801b288c55340018002016c017820c80030064033802f0002278c006803b02de02bc03280710276012409480550606294c4d589f108ca0d541af86b10cc6020c307840d00fa066408480d7037205e42e4403b801a019c00389f1075e069c078400d800e000418180d30c5a0032017c019026200040d2802f00ce01a44f1803b015e04a409180830d520bb4177803f008e0d4c0a2403f873a04441fd8527159e1aac31380050b862b8201dc1a5005e019c50180cc805f069401d8001003204c44f1809d04be04441d38327063200cc01780df0ac2009c51d402f84be03c4316800d05de00bc08883c70b4a18ac01f834d13be025a01fc62d02220f1c2d2862b0b4e0e2400682ef005e0b1420b819b012d00ee00080a3074e0ffc08e83c2805f02ec526400d80b21a84160846508c5000604d802f001a016c01e803b007e00040c0844c807f00f400c80c701f6280c07f813a800300f409a8095007e0fbc35380ff00de167c2e68627140e057c0b08a4b0002091429480b680df16ac5718194807f04d4059839f0c72039c2cf806f1452285456e8119035a00fa01dc25f005f019c006803d0572026c00c80ff005e04b401d813a805f03d401740ff8d4e0d3416082eb13a204ca017c6a707de0e5c09a831d0106058c0a98027143e0ce41a8834f0d56167c008802f0a4a17d433e824308b20a5a07ac033067203c2033c03d01450036033836114a6019c01e80f501fe097c0c0814f012a0fbc1cb8135063a18e410d89e502a2189c0b085c5154e292c1228a3709a2003405bc0b70a19019e0818019053a001c18180670d21040e01e8103000d041608280d08207294c1a680a301e2043c04d89c300660272073c9eb0b5a1714369810301cd066e33482e7034502ee1ba80ba80830bb4020414587ba05142624151826a0c742d6863313d6090c0a880708177152425183270932066c0ee82b30a0202ea07bc0f713ae02ca0d3c0330632028c58580cc834b01ec00341a38a4e11aa0d0c5b90da9))) (q (q (ReplayFast.packedGroup 5 0xf4051800b06aa2a641a6803900ea29dc04382a30b4e0e2401082c3082e198c04483ab0f962c040974021800200e409e80750546004c01e80a3001601e41768b01025e05d434380d88033063c3cd40138002004c03b80068027002c000801906c200f41a680790572004c06e812b0232009c50f85a30b4a16e43158a9113be03644a08781005202b200ec12302aa1b52009c01d0002006402d800b06c200f415c834d00ae00e4072812d005a1a1c0dd85a70b3e1694070808707c2170c2e8862b01d61e0409280d1140a0e741dc852302b6008433a815902ba096c03f801305520a1416b828302fa00aa010c001024e055c01b401d8032002c1b0803d05720d3401380170b4616942dc862b003a008407d8029018d008601e8021014500a636a8a0502aa048a010c6870376006401e800b06c20ae400b85a707c2167c2e185a30b721694315801d00520e24013834d026e148c010800100160d3401c80cf02b6013452c80b5033e0e5405881f507ba10042a482a90bf500a6013800100160d3401c80f702fe2a4451880b9025e1b540dd815a803b002c00c8361007a0ae400b85a707c20074005834d003200f41b082b9002e169431580a31522026a00ec001007205c400c8a9900f20cac1d3813f14e600cc2b081d103c226a4026819f03dd005e000801d143e005a011c02700160d3400080790066018c2d185b900431b54066401f810e026a00ec06314ee009c072401b8b4605540d0401580a60e7414786d4801f02040b482170319002e00e800100360cac00585b5002a00f454c807900720b0416282ef084e108400f844b0876028401880810cae0134071800f00420324520838a801f1564126800e803f0b0417782ed058a000400d832b0016005454c80790072015c08a80d3005200c432b849d0cbe1cfc284804d127a08cc01a801f070a16141ee8022806b10041c1858900472a7c0a485210045007e1c583e30f02007a018ca990072078c0f0808114f100a601c81f90af215fc245848f010201b41c940238046198a00ec01b0016005416082ed05de0074162402587de04ba00ec001152a29241958a9900f2029c1b78aab054a0a7c08386630a42024c08a401b8112000403c803d001601dc1628417014602ac00385b5026206ec01a400b807a000401c80570036007452982c5082e0b044ea82eb05de002c039849d093210344e08759004a028c0008079088a073c003807f024e0564066825f01da03cc052400b800201e422280a3000e002c014805f0062169a005c143001600d60888172806304c41c487cb011100be15c88fe803b006c16289d5003a012c048802f07b2) (ReplayFast.packedGroup 4 0xec063400d80160d541b080011532278c194804f00260d3402b839d154e007406f80e901061dec085812c8013002c1a6800100f2001c35e803d06c2028c004800d001e02b406e869f01b1003e005800106c2004c01e80a302fe003c03c868702e9003e005834d025a0094518400d8012001c00086bd007a028c0058361005e0d3403c800f025604b40638027002e167c2d185a50b8616e4315800c801f000403c86bd001200f400980a300160d840178007069a003c09080e9017e06ec01380170246006c05a400f800201e44f18009000e00f4051800b06c20d3422b800f00ca02b406e82bb062e0e740918027002a0554518400f800e1af40058361007a028c004802f037603c4000803d014629dc2d383e100160d3401c80270046056c05a80cc8013000435e803d0026028c0058361005e001c1a680790012052c0b2810103760064043814d028e100409f8aba8013001c00980010d7a00f4051800b06c200bc1a6807900660024043801105860bb404d8a99007201e409f8a730b260794314800f032e09f40c4826d01f1004600080790066105c04481730261002600086bd007a004c051800b06c200bc1a68079027a098c01082eb05e60ca416180f9082e022425381750ab200441df8009025d0086000813d00f2001c35e80330026)) (q (ReplayFast.packedGroup 2 0x134580847b0c51001e1c3837f13f900160038009000201e401e80a30156002c1a68177003d000e033800703020024005834d000605fc002800d07690016313862f0b8616a4002400d87de026a001c00106520604004801300ae002c54c836106aa000c02e859f0b4616942dc862b001a05ac05f80bd0216) (ReplayFast.packedGroup 0 0x80770026000401c800b0006001409f83a714e6001c03c83290072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16944 : (runProg 6 (evenMask 217) (s16944,get4 s16944 0) p16944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h68 h72 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u108 (R u98 (R u68 Z1859 68) 98) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s16944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6956,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 (R u27 Z1267 27) 57),(R u108 Z2467 108),Z3620⟩,⟨⟨(R u1 Z408 1),(R (R Z7202 u21 21) u85 85),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u94 Z1548 94),Z2821,Z3886⟩,⟨⟨(R u16 Z672 16),Z7389,(R u16 Z672 16),(R u16 Z672 16)⟩,(R u101 (R u98 Z1937 98) 101),(R u108 Z3097 108),(R Z5404 u56 56)⟩,⟨⟨Z922,(R Z7770 u104 104),Z922,Z922⟩,(R u108 Z2255 108),Z3299,(R (R Z6350 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z7007,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u27 Z1363 27),(R u98 Z2577 98),Z3718⟩,⟨⟨Z484,Z7229,Z484,Z484⟩,(R u91 Z1596 91),Z2889,Z4286⟩,⟨⟨(R u94 Z716 94),(R Z7541 u104 104),(R u94 Z716 94),(R u94 Z716 94)⟩,(R u101 Z1995 101),Z3155,(R Z5734 u56 56)⟩,⟨⟨(R u52 Z1002 52),Z7835,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u101 Z2311 101),Z3373,(R Z6464 u104 104)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1398 27),(R u52 Z2655 52),Z3795⟩,⟨⟨(R u91 Z548 91),Z7280,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R u121 Z2940 121),Z4550⟩,⟨⟨Z768,(R (R Z7577 u21 21) u85 85),Z768,Z768⟩,(R u121 Z2096 121),Z3232,Z6032⟩,⟨Z1134,Z2376,Z3433,(R Z6621 u104 104)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z7109,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R (R Z1472 u21 21) u30 30),(R u101 Z2734 101),Z3841⟩,⟨⟨(R u108 Z607 108),(R (R Z7331 u21 21) u85 85),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u37 Z1879 37),(R u121 Z2978 121),(R Z4714 u56 56)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z7625 u21 21) u85 85),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R u108 (R u98 Z2158 98) 108),Z3270,Z6150⟩,⟨Z1193,Z2431,Z3539,(R (R Z6904 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6965 u21 21) u85 85),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 (R u91 Z1293 91) 121),(R u57 Z2490 57),Z3658⟩,⟨⟨(R u65 Z437 65),Z7209,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1552 94),(R Z2831 u56 56),(R Z4150 u100 100)⟩,⟨⟨Z678,(R (R (R Z7493 u21 21) u85 85) u104 104),Z678,Z678⟩,(R u101 Z1941 101),(R u57 Z3112 57),(R Z5468 u100 100)⟩,⟨⟨(R Z933 u66 66),Z7782,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u108 Z2268 108),Z3304,(R (R Z6414 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7014 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1380 91),(R Z2589 u116 116),Z3743⟩,⟨⟨(R Z506 u66 66),Z7235,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1606,(R Z2909 u104 104),Z4302⟩,⟨⟨(R u16 Z726 16),Z7552,(R u16 Z726 16),(R u16 Z726 16)⟩,(R u101 Z1999 101),Z3175,(R Z5773 u100 100)⟩,⟨(R u68 Z1018 68),(R u101 Z2320 101),Z3380,(R Z6570 u104 104)⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z7059,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,(R u91 Z1421 91),(R u52 Z2662 52),Z3810⟩,⟨⟨(R u91 Z557 91),(R (R Z7307 u21 21) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1765,Z2946,Z4638⟩,⟨⟨(R Z773 u80 80),(R (R Z7602 u21 21) u85 85),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u121 Z2109 121),Z3245,(R (R Z6050 u21 21) u85 85)⟩,⟨(R u94 Z1139 94),Z2394,Z3447,Z6654⟩⟩,⟨⟨⟨Z300,Z7142,Z300,Z300⟩,(R Z1499 u85 85),Z2762,Z3860⟩,⟨⟨Z642,Z7338,Z642,Z642⟩,(R (R u37 Z1888 37) u38 38),(R u57 (R u27 Z3003 27) 57),(R (R Z5017 u56 56) u100 100)⟩,⟨⟨(R u65 Z859 65),Z7655,(R u65 Z859 65),(R u65 Z859 65)⟩,Z2188,Z3277,(R (R Z6184 u21 21) u85 85)⟩,⟨(R Z1198 u85 85),Z2435,Z3550,Z6914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6970 u21 21) u85 85),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1327,(R u121 Z2523 121),Z3689⟩,⟨⟨(R u65 Z450 65),(R (R Z7215 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1565 27),Z2850,Z4194⟩,⟨⟨(R u16 Z686 16),(R (R Z7499 u21 21) u85 85),(R u16 Z686 16),(R u16 Z686 16)⟩,(R u37 Z1961 37),(R u121 Z3132 121),(R Z5505 u56 56)⟩,⟨⟨(R u27 Z954 27),Z7789,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 (R Z2274 u100 100) 108),Z3313,(R (R (R Z6419 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7028,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1385 91),(R u52 Z2604 52),Z3750⟩,⟨⟨(R Z511 u66 66),Z7262,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u94 Z1634 94),(R u57 Z2928 57),Z4458⟩,⟨⟨(R u16 Z731 16),Z7559,(R u16 Z731 16),(R u16 Z731 16)⟩,(R (R Z2033 u8 8) u38 38),(R u94 Z3197 94),(R (R Z5783 u56 56) u100 100)⟩,⟨(R u68 Z1032 68),Z2345,Z3386,Z6582⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7090,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1425 91),(R (R u52 Z2670 52) u56 56),Z3816⟩,⟨⟨(R u16 Z566 16),Z7317,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1791,(R u57 Z2952 57),(R Z4659 u56 56)⟩,⟨⟨(R u16 Z780 16),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u16 Z780 16),(R u16 Z780 16)⟩,Z2136,Z3258,(R Z6072 u104 104)⟩,⟨Z1148,Z2405,Z3472,Z6885⟩⟩,⟨⟨⟨(R Z324 u8 8),Z7161,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u94 Z1534 94),(R (R Z2779 u38 38) u56 56),Z3868⟩,⟨⟨Z648,Z7368,Z648,Z648⟩,(R u101 Z1893 101),(R u121 (R u91 Z3029 91) 121),(R (R Z5153 u56 56) u100 100)⟩,⟨⟨Z894,(R Z7662 u104 104),Z894,Z894⟩,(R u108 Z2200 108),(R Z3288 u56 56),(R (R Z6242 u21 21) u85 85)⟩,⟨(R (R Z1225 u8 8) u56 56),Z2443,Z3572,(R Z6924 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7001 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1347,(R u52 Z2542 52),Z3694⟩,⟨⟨Z472,(R (R Z7222 u21 21) u85 85),Z472,Z472⟩,(R u91 Z1584 91),Z2856,Z4266⟩,⟨⟨Z704,(R Z7531 u104 104),Z704,Z704⟩,(R u37 Z1971 37),(R u121 Z3142 121),(R Z5647 u56 56)⟩,⟨⟨(R u91 Z977 91),(R Z7806 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z2281 37),Z3326,(R (R Z6430 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7035,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u91 Z1392 91),(R Z2642 u116 116),Z3756⟩,⟨⟨(R u27 Z531 27),(R Z7269 u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1657 u80 80),(R u121 Z2933 121),Z4534⟩,⟨⟨Z739,(R (R Z7572 u21 21) u85 85),Z739,Z739⟩,(R u57 Z2067 57),Z3205,(R Z5849 u56 56)⟩,⟨Z1108,(R Z2354 u38 38),Z3415,(R Z6610 u104 104)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z7101 u21 21) u85 85),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1430 91),(R u37 Z2706 37),Z3824⟩,⟨⟨(R u108 Z595 108),(R (R Z7326 u21 21) u85 85),(R u108 Z595 108),(R u108 Z595 108)⟩,(R (R Z1815 u97 97) u100 100),(R u121 Z2974 121),Z4682⟩,⟨⟨(R u16 Z790 16),(R (R Z7620 u21 21) u85 85),(R u16 Z790 16),(R u16 Z790 16)⟩,(R u98 Z2152 98),Z3264,(R (R Z6118 u21 21) u85 85)⟩,⟨(R Z1170 u21 21),Z2418,Z3495,Z6898⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),(R (R Z7175 u21 21) u85 85),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,(R u94 Z1541 94),Z2802,Z3881⟩,⟨⟨Z668,(R Z7375 u104 104),Z668,Z668⟩,(R u101 Z1901 101),Z3052,(R Z5294 u56 56)⟩,⟨⟨Z909,Z7675,Z909,Z909⟩,Z2222,Z3295,(R Z6264 u104 104)⟩,⟨Z1236,(R u16 Z2450 16),Z3589,Z6950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6959 u21 21) u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u57 (R u27 Z1269 27) 57),(R u108 Z2473 108),Z3642⟩,⟨⟨(R u1 Z411 1),Z7203,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u94 Z1549 94),(R Z2827 u56 56),Z3891⟩,⟨⟨(R u16 Z673 16),Z7395,(R u16 Z673 16),(R u16 Z673 16)⟩,(R u101 (R u98 Z1938 98) 101),(R Z3100 u116 116),(R Z5408 u56 56)⟩,⟨⟨Z924,(R Z7773 u104 104),Z924,Z924⟩,(R u108 Z2256 108),Z3300,Z6366⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1377 27),(R u98 Z2584 98),Z3719⟩,⟨⟨Z492,(R Z7230 u104 104),Z492,Z492⟩,(R u91 Z1597 91),Z2894,Z4290⟩,⟨⟨(R u94 Z717 94),(R Z7543 u104 104),(R u94 Z717 94),(R u94 Z717 94)⟩,(R u101 Z1996 101),Z3158,(R Z5747 u56 56)⟩,⟨⟨(R u52 Z1004 52),Z7836,(R u52 Z1004 52),(R u52 Z1004 52)⟩,(R u101 Z2313 101),Z3375,Z6472⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7047,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1399 27),(R u52 Z2656 52),Z3799⟩,⟨⟨(R u91 Z550 91),Z7281,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R u121 Z2942 121),(R (R Z4574 u56 56) u100 100)⟩,⟨⟨Z770,(R (R (R Z7597 u21 21) u85 85) u104 104),Z770,Z770⟩,(R u121 Z2100 121),Z3233,Z6036⟩,⟨(R u94 Z1135 94),Z2377,Z3441,(R Z6623 u104 104)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z7110 u104 104),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u94 Z1476 94),(R u101 Z2738 101),Z3854⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z7334,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,(R u37 Z1880 37),(R u121 Z2980 121),Z4722⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z7630 u21 21) u85 85),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,(R u98 Z2161 98),Z3271,Z6162⟩,⟨Z1194,Z2432,Z3540,Z6905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6966 u21 21) u85 85),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u121 (R u91 Z1295 91) 121),Z2511,Z3661⟩,⟨⟨(R u65 Z441 65),Z7210,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1554 27),Z2837,Z4162⟩,⟨⟨Z680,(R (R Z7495 u21 21) u85 85),Z680,Z680⟩,Z1958,(R u57 Z3117 57),(R (R Z5469 u56 56) u100 100)⟩,⟨⟨(R Z934 u66 66),Z7784,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u108 (R Z2270 u100 100) 108),Z3307,(R (R Z6416 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7015 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1381 91),Z2594,Z3746⟩,⟨⟨(R Z507 u66 66),Z7236,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u16 Z1614 16),(R (R Z2910 u104 104) u116 116),Z4306⟩,⟨⟨(R u16 Z727 16),Z7554,(R u16 Z727 16),(R u16 Z727 16)⟩,(R u101 Z2000 101),(R Z3180 u30 30),(R (R Z5775 u56 56) u100 100)⟩,⟨(R u68 Z1021 68),(R u101 Z2322 101),Z3382,(R Z6571 u104 104)⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z7065,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,(R u91 Z1422 91),(R u52 Z2663 52),Z3811⟩,⟨⟨(R u91 Z558 91),Z7311,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1786,(R u57 Z2947 57),Z4650⟩,⟨⟨(R Z774 u80 80),(R (R Z7603 u21 21) u85 85),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z2112 u97 97),Z3246,(R (R Z6052 u21 21) u85 85)⟩,⟨Z1140,Z2398,Z3449,Z6656⟩⟩,⟨⟨⟨(R Z321 u8 8),Z7143,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u94 Z1527 94),(R (R Z2774 u38 38) u56 56),Z3861⟩,⟨⟨Z643,Z7340,Z643,Z643⟩,(R u101 Z1889 101),(R u57 (R u27 Z3012 27) 57),(R Z5084 u56 56)⟩,⟨⟨(R u65 Z866 65),Z7657,(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z2193 u44 44),Z3280,Z6188⟩,⟨Z1201,Z2437,Z3551,Z6915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6977,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1329 u30 30),(R u121 Z2529 121),Z3690⟩,⟨⟨Z455,(R (R Z7218 u21 21) u85 85),Z455,Z455⟩,(R u27 Z1566 27),Z2853,(R Z4238 u56 56)⟩,⟨⟨Z689,Z7503,Z689,Z689⟩,(R u37 Z1962 37),(R u121 Z3136 121),(R Z5568 u56 56)⟩,⟨⟨(R u91 Z967 91),Z7794,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 (R Z2275 u100 100) 108),Z3315,(R (R (R Z6420 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7029,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1387 91),Z2632,Z3752⟩,⟨⟨Z512,Z7263,Z512,Z512⟩,Z1641,(R u57 Z2929 57),Z4502⟩,⟨⟨(R u16 Z732 16),Z7564,(R u16 Z732 16),(R u16 Z732 16)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3198,(R Z5843 u56 56)⟩,⟨(R Z1037 u116 116),(R Z2350 u38 38),Z3388,Z6592⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7095 u21 21) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1426 91),(R (R u52 Z2673 52) u56 56),Z3817⟩,⟨⟨(R u16 Z577 16),(R (R Z7320 u21 21) u85 85),(R u16 Z577 16),(R u16 Z577 16)⟩,(R (R Z1812 u97 97) u100 100),(R u57 Z2953 57),Z4662⟩,⟨⟨(R u16 Z783 16),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u16 Z783 16),(R u16 Z783 16)⟩,(R (R Z2141 u34 34) u44 44),Z3259,Z6082⟩,⟨Z1156,Z2406,Z3475,(R (R Z6888 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z7162,(R u72 Z334 72),(R u72 Z334 72)⟩,(R u94 Z1538 94),Z2790,Z3873⟩,⟨⟨Z656,(R Z7371 u104 104),Z656,Z656⟩,(R u101 Z1895 101),(R u121 (R u91 Z3038 91) 121),(R Z5174 u56 56)⟩,⟨⟨Z905,(R Z7664 u104 104),Z905,Z905⟩,(R u108 Z2201 108),(R Z3290 u56 56),(R (R Z6244 u21 21) u85 85)⟩,⟨(R (R Z1226 u8 8) u56 56),(R u16 Z2444 16),Z3574,Z6926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1350 94),(R u52 Z2552 52),Z3696⟩,⟨⟨Z475,(R (R Z7224 u21 21) u85 85),Z475,Z475⟩,(R u91 Z1585 91),Z2857,Z4270⟩,⟨⟨(R u94 Z705 94),Z7533,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u37 Z1972 37),(R u121 Z3143 121),(R (R Z5668 u56 56) u100 100)⟩,⟨⟨(R u91 Z980 91),(R Z7809 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z2284 37),Z3331,(R (R Z6432 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7036,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u91 Z1393 91),(R Z2644 u116 116),Z3757⟩,⟨⟨Z534,(R Z7270 u104 104),Z534,Z534⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2934 121),(R Z4538 u56 56)⟩,⟨⟨Z761,(R (R Z7573 u21 21) u85 85),Z761,Z761⟩,(R u57 Z2076 57),Z3211,(R Z5857 u56 56)⟩,⟨Z1111,(R Z2355 u38 38),Z3420,(R Z6612 u104 104)⟩⟩,⟨⟨⟨Z247,(R (R Z7102 u21 21) u85 85),Z247,Z247⟩,Z1447,(R Z2722 u21 21),Z3830⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R (R Z7327 u21 21) u85 85),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,(R Z1817 u97 97),(R u121 Z2975 121),(R Z4693 u56 56)⟩,⟨⟨(R u16 Z796 16),(R (R Z7621 u21 21) u85 85),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u108 (R u98 Z2154 98) 108),Z3265,Z6136⟩,⟨(R Z1174 u21 21),Z2427,Z3508,Z6899⟩⟩,⟨⟨⟨(R u72 (R u68 Z391 68) 72),Z7179,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,(R u94 Z1542 94),Z2803,Z3882⟩,⟨⟨Z669,(R Z7376 u104 104),Z669,Z669⟩,(R u101 Z1902 101),(R u52 Z3070 52),(R Z5303 u56 56)⟩,⟨⟨Z913,Z7676,Z913,Z913⟩,(R u108 Z2250 108),Z3296,Z6270⟩,⟨Z1242,(R u16 Z2451 16),Z3591,(R Z6951 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6962 u21 21) u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 (R u27 Z1270 27) 57),(R (R Z2485 u80 80) u104 104),Z3645⟩,⟨⟨(R u1 Z417 1),Z7206,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u94 Z1550 94),(R Z2829 u56 56),Z4058⟩,⟨⟨(R u16 Z675 16),(R (R Z7489 u21 21) u85 85),(R u16 Z675 16),(R u16 Z675 16)⟩,(R u101 Z1939 101),Z3105,(R Z5412 u56 56)⟩,⟨⟨(R Z930 u66 66),(R Z7774 u104 104),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u108 Z2259 108),Z3301,(R Z6370 u104 104)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z7010 u104 104),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u91 Z1378 91),(R u98 Z2586 98),Z3721⟩,⟨⟨Z498,Z7232,Z498,Z498⟩,(R u91 Z1598 91),Z2900,Z4294⟩,⟨⟨(R Z719 u80 80),(R Z7544 u104 104),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u101 Z1997 101),Z3166,(R Z5769 u100 100)⟩,⟨⟨(R u52 Z1007 52),Z7840,(R u52 Z1007 52),(R u52 Z1007 52)⟩,(R u101 Z2316 101),Z3376,Z6484⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7050,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1400 27),(R u52 Z2657 52),Z3803⟩,⟨⟨(R u91 Z554 91),Z7284,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R u121 Z2943 121),(R Z4578 u100 100)⟩,⟨⟨(R Z771 u80 80),(R (R Z7599 u21 21) u85 85),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u121 Z2102 121),Z3234,Z6038⟩,⟨(R u94 Z1136 94),Z2382,Z3443,(R Z6624 u104 104)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z7112,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u94 Z1477 94),(R u101 Z2740 101),Z3858⟩,⟨⟨Z618,(R Z7335 u104 104),Z618,Z618⟩,(R u37 Z1881 37),(R u121 Z2981 121),Z4726⟩,⟨⟨(R u1 Z833 1),(R Z7652 u104 104),(R u1 Z833 1),(R u1 Z833 1)⟩,(R u98 Z2163 98),Z3274,Z6166⟩,⟨(R Z1196 u85 85),Z2433,Z3545,(R Z6909 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6968 u21 21) u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 (R u91 Z1296 91) 121),(R u121 Z2516 121),Z3663⟩,⟨⟨(R u65 Z443 65),Z7212,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1560 27),Z2839,Z4178⟩,⟨⟨(R u16 Z682 16),(R (R Z7496 u21 21) u85 85),(R u16 Z682 16),(R u16 Z682 16)⟩,(R u37 Z1959 37),(R u57 Z3118 57),(R Z5490 u56 56)⟩,⟨⟨(R Z935 u66 66),Z7785,(R Z935 u66 66),(R Z935 u66 66)⟩,(R u108 (R Z2271 u100 100) 108),Z3311,(R (R (R Z6417 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨Z88,Z7022,Z88,Z88⟩,(R u91 Z1383 91),(R u52 Z2597 52),Z3747⟩,⟨⟨(R Z509 u66 66),(R Z7257 u104 104),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u16 Z1623 16),(R (R Z2911 u104 104) u116 116),Z4310⟩,⟨⟨(R u16 Z728 16),Z7555,(R u16 Z728 16),(R u16 Z728 16)⟩,Z2016,(R u94 Z3188 94),(R (R Z5779 u56 56) u100 100)⟩,⟨(R u68 Z1027 68),Z2325,Z3384,(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R Z7082 u21 21) u85 85),(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,(R u91 Z1423 91),(R u52 Z2667 52),Z3813⟩,⟨⟨Z560,(R Z7312 u104 104),Z560,Z560⟩,Z1787,(R u57 Z2949 57),Z4654⟩,⟨⟨(R Z775 u80 80),(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z775 u80 80),(R Z775 u80 80)⟩,Z2117,Z3252,Z6068⟩,⟨(R u94 Z1141 94),Z2403,Z3469,Z6664⟩⟩,⟨⟨⟨(R Z322 u8 8),Z7158,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u94 Z1531 94),(R (R Z2776 u38 38) u56 56),Z3863⟩,⟨⟨Z645,(R Z7362 u104 104),Z645,Z645⟩,(R u101 Z1891 101),(R u57 (R u27 Z3014 27) 57),(R Z5111 u56 56)⟩,⟨⟨(R Z878 u85 85),Z7658,(R Z878 u85 85),(R Z878 u85 85)⟩,(R Z2194 u44 44),Z3283,(R Z6204 u104 104)⟩,⟨Z1206,Z2438,Z3563,Z6918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6979,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1330 u30 30),(R u121 Z2532 121),Z3691⟩,⟨⟨Z459,(R (R (R Z7219 u21 21) u85 85) u104 104),Z459,Z459⟩,(R u27 Z1570 27),Z2854,Z4242⟩,⟨⟨Z702,Z7507,Z702,Z702⟩,(R u37 Z1969 37),(R u121 Z3137 121),(R (R Z5613 u56 56) u100 100)⟩,⟨⟨(R u91 Z971 91),(R Z7803 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2276,Z3316,(R (R Z6425 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7030,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1388 91),Z2639,Z3754⟩,⟨⟨(R u27 Z518 27),(R Z7266 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u94 Z1645 94),(R u121 Z2930 121),Z4526⟩,⟨⟨(R u16 Z733 16),(R (R Z7569 u21 21) u85 85),(R u16 Z733 16),(R u16 Z733 16)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u94 Z3199 94),(R Z5847 u56 56)⟩,⟨Z1095,(R Z2351 u38 38),Z3390,Z6596⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z7098 u21 21) u85 85),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1427 91),Z2700,Z3818⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z7323 u21 21) u85 85),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,(R (R Z1813 u97 97) u100 100),(R u57 Z2956 57),Z4666⟩,⟨⟨(R u16 Z784 16),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u108 (R u98 Z2145 98) 108),Z3260,Z6092⟩,⟨Z1158,Z2407,Z3489,Z6892⟩⟩,⟨⟨⟨Z352,Z7165,Z352,Z352⟩,(R u94 Z1539 94),Z2792,Z3875⟩,⟨⟨Z665,(R Z7372 u104 104),Z665,Z665⟩,(R u101 Z1896 101),(R u121 (R u91 Z3040 91) 121),(R Z5187 u56 56)⟩,⟨⟨Z906,(R Z7665 u104 104),Z906,Z906⟩,(R u108 Z2203 108),Z3291,Z6258⟩,⟨(R (R Z1227 u8 8) u56 56),(R u16 Z2445 16),Z3575,Z6930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7004,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 Z1351 94),(R u52 Z2554 52),Z3697⟩,⟨⟨Z481,(R (R Z7225 u21 21) u85 85),Z481,Z481⟩,(R u91 Z1586 91),Z2858,Z4278⟩,⟨⟨(R u94 Z707 94),Z7537,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u37 Z1973 37),(R u121 Z3144 121),(R Z5702 u56 56)⟩,⟨⟨Z985,(R Z7811 u104 104),Z985,Z985⟩,(R u37 Z2285 37),Z3341,(R (R Z6438 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7040 u21 21) u85 85),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1394,(R Z2645 u116 116),Z3763⟩,⟨⟨(R u91 Z541 91),(R Z7271 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2936 121),Z4542⟩,⟨⟨Z764,(R (R Z7575 u21 21) u85 85),Z764,Z764⟩,Z2086,Z3219,(R Z5863 u56 56)⟩,⟨Z1114,Z2367,Z3425,(R Z6618 u104 104)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7104 u21 21) u85 85),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R (R Z1468 u21 21) u30 30),(R u101 Z2729 101),Z3833⟩,⟨⟨(R u68 Z605 68),(R (R Z7329 u21 21) u85 85),(R u68 Z605 68),(R u68 Z605 68)⟩,(R u52 Z1824 52),(R u121 Z2976 121),Z4698⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z7622 u21 21) u85 85),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R u108 Z2156 108),Z3267,Z6146⟩,⟨Z1181,Z2429,Z3536,Z6900⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z7180 u104 104),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,(R u94 Z1543 94),Z2804,Z3883⟩,⟨⟨Z670,Z7385,Z670,Z670⟩,(R u101 (R Z1904 u97 97) 101),(R Z3075 u44 44),(R Z5307 u56 56)⟩,⟨⟨Z914,Z7679,Z914,Z914⟩,(R u108 Z2252 108),Z3297,Z6274⟩,⟨(R u72 Z1243 72),(R u16 Z2455 16),Z3596,Z6953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 (R u91 Z1284 91) 121),Z2488,Z3652⟩,⟨⟨(R u65 Z434 65),(R Z7207 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 Z1551 94),(R Z2830 u56 56),Z4110⟩,⟨⟨Z676,(R (R Z7492 u21 21) u85 85),Z676,Z676⟩,(R u101 Z1940 101),(R u57 Z3106 57),(R Z5460 u56 56)⟩,⟨⟨(R Z932 u66 66),(R Z7775 u104 104),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u108 Z2262 108),Z3302,(R (R Z6402 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7011 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1379 91),(R u98 Z2587 98),Z3742⟩,⟨⟨Z501,Z7233,Z501,Z501⟩,Z1603,(R (R Z2908 u104 104) u116 116),(R Z4298 u56 56)⟩,⟨⟨Z724,(R Z7545 u104 104),Z724,Z724⟩,(R u101 Z1998 101),Z3172,(R (R Z5770 u56 56) u100 100)⟩,⟨⟨(R Z1010 u4 4),Z7846,(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R u101 Z2317 101),Z3378,(R Z6569 u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7055 u21 21) u85 85),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1402 27),(R u52 Z2661 52),Z3809⟩,⟨⟨(R u91 Z555 91),Z7290,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u121 Z2945 121),(R Z4586 u100 100)⟩,⟨⟨(R Z772 u80 80),(R (R Z7600 u21 21) u85 85),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u121 Z2106 121),Z3239,(R (R Z6049 u21 21) u85 85)⟩,⟨(R u94 Z1138 94),Z2388,Z3446,(R Z6628 u104 104)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7115,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u94 Z1483 94),Z2753,Z3859⟩,⟨⟨Z640,Z7337,Z640,Z640⟩,(R u37 Z1885 37),(R u121 Z2982 121),Z4730⟩,⟨⟨(R u1 Z840 1),Z7654,(R u1 Z840 1),(R u1 Z840 1)⟩,Z2170,Z3276,(R (R Z6182 u21 21) u85 85)⟩,⟨(R Z1197 u85 85),Z2434,Z3546,Z6911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6969 u21 21) u85 85),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1321,(R u121 Z2519 121),Z3670⟩,⟨⟨(R u65 Z447 65),Z7214,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u27 Z1564 27),Z2841,Z4182⟩,⟨⟨(R u16 Z684 16),(R (R Z7498 u21 21) u85 85),(R u16 Z684 16),(R u16 Z684 16)⟩,(R u37 Z1960 37),(R u57 Z3123 57),(R Z5503 u56 56)⟩,⟨⟨(R u27 Z941 27),Z7788,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 (R Z2273 u100 100) 108),Z3312,(R (R (R Z6418 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7024,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1384 91),(R u52 Z2600 52),Z3749⟩,⟨⟨(R Z510 u66 66),Z7259,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u16 Z1626 16),(R u57 Z2924 57),Z4410⟩,⟨⟨(R u16 Z729 16),Z7558,(R u16 Z729 16),(R u16 Z729 16)⟩,(R (R Z2032 u38 38) u56 56),(R u94 Z3193 94),(R Z5781 u100 100)⟩,⟨(R u68 Z1029 68),Z2329,Z3385,Z6580⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z7086,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1424 91),(R (R u52 Z2669 52) u56 56),Z3814⟩,⟨⟨Z565,Z7314,Z565,Z565⟩,Z1788,(R u57 Z2950 57),(R Z4658 u56 56)⟩,⟨⟨Z776,(R (R (R Z7607 u21 21) u85 85) u104 104),Z776,Z776⟩,Z2124,Z3253,(R Z6070 u104 104)⟩,⟨(R Z1144 u85 85),Z2404,Z3470,Z6884⟩⟩,⟨⟨⟨(R Z323 u8 8),Z7160,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u94 Z1532 94),(R (R Z2777 u38 38) u56 56),Z3866⟩,⟨⟨Z647,Z7367,Z647,Z647⟩,(R u101 Z1892 101),(R u57 (R u27 Z3015 27) 57),(R Z5150 u100 100)⟩,⟨⟨Z883,(R Z7661 u104 104),Z883,Z883⟩,(R u108 Z2198 108),(R Z3285 u56 56),Z6238⟩,⟨(R (R Z1224 u8 8) u56 56),(R u16 Z2439 16),Z3564,(R (R Z6919 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6980,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u94 Z1344 94),Z2541,Z3692⟩,⟨⟨Z471,(R (R Z7221 u21 21) u85 85),Z471,Z471⟩,(R u27 Z1571 27),Z2855,Z4262⟩,⟨⟨(R u94 Z703 94),Z7509,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u37 Z1970 37),(R u121 Z3138 121),(R Z5634 u56 56)⟩,⟨⟨(R u91 Z973 91),(R Z7805 u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z2278 37),Z3317,(R (R Z6426 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1390 91),(R Z2641 u116 116),Z3755⟩,⟨⟨(R u27 Z522 27),(R Z7267 u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1650,(R u121 Z2931 121),Z4530⟩,⟨⟨(R u16 Z734 16),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u16 Z734 16),(R u16 Z734 16)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u94 Z3202 94),(R Z5848 u56 56)⟩,⟨Z1107,(R Z2353 u38 38),Z3413,(R Z6608 u104 104)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1429 91),(R u37 Z2703 37),Z3823⟩,⟨⟨(R u68 Z593 68),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u68 Z593 68),(R u68 Z593 68)⟩,(R (R Z1814 u97 97) u100 100),(R u121 Z2973 121),Z4670⟩,⟨⟨(R u16 Z787 16),(R (R Z7618 u21 21) u85 85),(R u16 Z787 16),(R u16 Z787 16)⟩,(R u108 Z2147 108),Z3262,Z6096⟩,⟨(R Z1169 u21 21),Z2414,Z3491,Z6896⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z7170,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,(R u94 Z1540 94),Z2800,Z3880⟩,⟨⟨Z666,(R Z7374 u104 104),Z666,Z666⟩,(R u101 Z1897 101),(R u121 (R u91 Z3041 91) 121),(R (R Z5273 u56 56) u100 100)⟩,⟨⟨Z907,Z7673,Z907,Z907⟩,(R u108 Z2205 108),Z3292,Z6260⟩,⟨(R u72 Z1235 72),Z2449,Z3579,(R (R Z6946 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7006,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1357,(R u98 Z2573 98),Z3708⟩,⟨⟨Z483,(R (R Z7226 u21 21) u85 85),Z483,Z483⟩,(R u91 Z1591 91),Z2887,Z4282⟩,⟨⟨(R u94 Z714 94),(R Z7540 u104 104),(R u94 Z714 94),(R u94 Z714 94)⟩,(R u37 Z1974 37),(R u121 Z3150 121),(R (R Z5713 u56 56) u100 100)⟩,⟨⟨Z989,Z7834,Z989,Z989⟩,(R u37 Z2291 37),Z3372,Z6460⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7041,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u27 Z1397 27),(R u52 Z2649 52),Z3767⟩,⟨⟨(R u91 Z544 91),Z7278,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2939 121),Z4546⟩,⟨⟨Z765,(R (R Z7576 u21 21) u85 85),Z765,Z765⟩,(R u121 Z2093 121),Z3225,Z6030⟩,⟨(R u94 Z1132 94),Z2368,Z3432,(R Z6620 u104 104)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7105 u21 21) u85 85),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R (R Z1469 u21 21) u30 30),(R u101 Z2732 101),Z3835⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R (R Z7330 u21 21) u85 85),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,(R (R (R Z1840 u4 4) u34 34) u44 44),(R u121 Z2977 121),(R Z4710 u56 56)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z7624 u21 21) u85 85),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R u108 (R u98 Z2157 98) 108),Z3268,Z6148⟩,⟨Z1183,Z2430,Z3538,Z6901⟩⟩,⟨⟨⟨Z406,Z7182,Z406,Z406⟩,(R u94 Z1547 94),Z2806,Z3884⟩,⟨⟨Z671,Z7386,Z671,Z671⟩,(R u101 (R u98 Z1936 98) 101),(R u108 Z3090 108),(R (R Z5378 u56 56) u100 100)⟩,⟨⟨Z918,Z7680,Z918,Z918⟩,(R u108 Z2253 108),Z3298,Z6282⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u108 Z2462 108),Z3613,Z6954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16944 ok16944)
