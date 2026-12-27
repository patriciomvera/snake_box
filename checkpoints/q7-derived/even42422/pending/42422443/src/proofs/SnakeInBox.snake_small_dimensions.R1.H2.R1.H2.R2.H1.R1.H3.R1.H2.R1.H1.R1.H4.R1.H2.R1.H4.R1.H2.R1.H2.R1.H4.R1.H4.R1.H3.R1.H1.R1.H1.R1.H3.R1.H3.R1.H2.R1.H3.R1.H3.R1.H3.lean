import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s28639 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 864785696119324716) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 1117019164847833190) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151776) (lf 8117414146134136815628) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175128751) (lf 8707863122861712195676) (lf 16175128751) (lf 16175128751))) (node (node (lf 9731940485) (lf 954857689203441688) (lf 9731940485) (lf 9731940485)) (node (lf 1417261) (lf 999897532962947084) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8117504219226196017166) (lf 14295916691) (lf 14295916691)) (lf 974951)) (node (node (lf 88520954929289) (lf 1144024267119116318) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 1112518863621029958) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 1153009474127396896) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808625)) (node (node (lf 88521357615247) (lf 116561655742510) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570745373) (lf 9445624753240890982408) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 999907975236206640) (lf 1892455) (lf 1892455)) (lf 3539315))) (node (node (node (lf 1006706695) (lf 1135006071808557108) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 1135032464651026532) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 8191345237617185357836) (lf 114912455614601) (lf 114912455614601)) (lf 70926084153393)) (node (node (lf 86871083442310) (lf 8855464059666025971736) (lf 86871083442310) (lf 86871083442310)) (node (lf 15906218125) (lf 1153019920428040206) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 7305631313796454940698) (lf 118211661586583) (lf 118211661586583)) (lf 8523849851)) (node (node (lf 102814874558611) (lf 116561655693352) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543145) (lf 6051162634893771505672) (lf 4362543145) (lf 4362543145)) (node (lf 53332689952801) (lf 9445669802431304302624) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002361)) (node (node (lf 8191075032088930599054) (lf 9298023806540972556346) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971885) (lf 639588116121894924) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454227497) (lf 1062977062656868400) (lf 62129454227497) (lf 62129454227497)) (lf 711652313672171544))) (node (node (node (lf 1610686470) (lf 14228717712) (lf 1610686470) (lf 1610686470)) (node (lf 15503532199) (lf 9372081028500401651824) (lf 15503532199) (lf 15503532199)) (node (lf 1712269) (lf 720654008926339086) (lf 1712269) (lf 1712269)) (lf 2056437)) (node (node (lf 936836693155233932) (lf 9297933718055750565916) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737416622125) (lf 1044933530847346724) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869907) (lf 1062934181702926362) (lf 6241869907) (lf 6241869907)) (lf 114852675792889672121417788)) (node (node (lf 51129237069837) (lf 9298275998224501112872) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 693629112627183624) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 7305757420083579682852) (lf 141302345490593) (lf 141302345490593)) (lf 9482770504547611443392)) (node (node (lf 106113677910173) (lf 9150593972437638709312) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 8559982881516640485388) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899593) (lf 9445723861019995635772) (lf 136904835899593) (lf 136904835899593)) (lf 116558702706716))) (node (node (node (lf 110512261243017) (lf 1080987065535823968) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 1062947927477813256) (lf 101716168319113) (lf 101716168319113)) (node (lf 61579094270030) (lf 990869989521489934) (lf 61579094270030) (lf 61579094270030)) (lf 8121131061)) (node (node (lf 5838675991) (lf 1008922875233304604) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 891816092325429308) (lf 1532083) (lf 1532083)) (node (lf 16980353237) (lf 9445723842328297963546) (lf 16980353237) (lf 16980353237)) (lf 2089087)) (node (node (lf 121508719730843) (lf 1144024268058640428) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 8707601867903835865096) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930430971941) (lf 8560280132286187012132) (lf 59930430971941) (lf 59930430971941)) (lf 3375425)) (node (node (lf 123708011454617) (lf 139652205445246) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567457) (lf 7674584201973245181964) (lf 70922862567457) (lf 70922862567457)) (node (lf 558507933760831588) (lf 8707863110767084290118) (lf 558507933760831588) (lf 558507933760831588)) (lf 1116979578671136798)))) (node (node (node (node (lf 18692905713670) (lf 1026915282704957484) (lf 18692905713670) (lf 18692905713670)) (node (lf 55528894308389) (lf 1144046260170244208) (lf 55528894308389) (lf 55528894308389)) (node (lf 56080865017927) (lf 9445579719443640451084) (lf 56080865017927) (lf 56080865017927)) (node (lf 139654084739246) (lf 9445795936206219739228) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 11611119757) (lf 7084387477402337886232) (lf 11611119757) (lf 11611119757)) (node (lf 33538393350157) (lf 1112518859728715788) (lf 33538393350157) (lf 33538393350157)) (node (lf 14765695186) (lf 9445669792535699652622) (lf 14765695186) (lf 14765695186)) (lf 2023655)) (node (node (lf 101165808427158) (lf 9298239963929923944478) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466535) (lf 999913478498795600) (lf 1466535) (lf 1466535)) (node (lf 139653010940062) (lf 8191201133424225517600) (lf 139653010940062) (lf 139653010940062)) (lf 70927023743041)) (node (node (lf 122606352326807) (lf 900825490670485556) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472891) (lf 8707800026287440527368) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638257863) (lf 990906273405468720) (lf 15638257863) (lf 15638257863)) (lf 3473785))) (node (node (node (lf 4765048839) (lf 1008908580776837178) (lf 4765048839) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 1144052858045317244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114362699792520) (lf 8560289126291302236172) (lf 114362699792520) (lf 114362699792520)) (lf 17248952557)) (node (node (lf 79724190736521) (lf 7084306414808068325404) (lf 79724190736521) (lf 79724190736521)) (node (lf 1062952877763625100) (lf 936847139119169562) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108003719927611542) (lf 8707583863400931000346) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114833147)) (node (node (lf 102265185861787) (lf 1080973873006903336) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120639513) (lf 7674476113383164837896) (lf 8120639513) (lf 8120639513)) (node (lf 6510321697) (lf 9445723845626832846880) (lf 6510321697) (lf 6510321697)) (lf 141304358969537)) (node (node (lf 8191210140077751713934) (lf 1117009268303659066) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 8117206980551277395980) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 504460889471877160) (lf 8191246184813662093372) (lf 504460889471877160) (lf 504460889471877160)) (lf 116558434271256))) (node (node (node (lf 92918464454791) (lf 131954818285680) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 806222407751811080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137731724) (lf 8707583856803861233678) (lf 129757137731724) (lf 129757137731724)) (lf 2056439)) (node (node (lf 188435) (lf 7084360458003596869660) (lf 188435) (lf 188435)) (node (lf 62126769446959) (lf 135802302988336) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 8560136011600552755226) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 6241394717) (lf 8264952087519248678956) (lf 6241394717) (lf 6241394717)) (node (lf 105016045559963) (lf 8707556831907562078216) (lf 105016045559963) (lf 105016045559963)) (node (lf 1013431976714698912) (lf 8707709969688055742500) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375401)) (node (node (lf 123705863954585) (lf 9150666030031676768320) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 720652909414711308) (lf 12953575583) (lf 12953575583)) (node (lf 132506789159081) (lf 9445777904215524180028) (lf 132506789159081) (lf 132506789159081)) (lf 1116978479159509020))) (node (node (node (lf 7379454317793297612932) (lf 1080989264559079524) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 828755251310133384) (lf 639588120886624268) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948553) (lf 1152999578522746894) (lf 16174948553) (lf 16174948553)) (lf 16980582645)) (node (node (lf 14429659287) (lf 9371909845535072895004) (lf 14429659287) (lf 14429659287)) (node (lf 4094074917) (lf 1112503469786923068) (lf 4094074917) (lf 4094074917)) (node (lf 1135030266232471708) (lf 738678303040503840) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249067231)) (node (node (lf 846764701413228684) (lf 8412724198492798189612) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064438813) (lf 990866690986606600) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280612) (lf 8707863092075386617892) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)) (node (node (lf 8265006124671624773784) (lf 1144031966519083094) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241696) (lf 8707601870102859120652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 558507933760782380) (lf 9445795924111591833670) (lf 558507933760782380) (lf 558507933760782380)) (lf 783718703803252776)))) (node (node (node (node (lf 1204359) (lf 109962840899630) (lf 1204359) (lf 1204359)) (node (lf 450388552992489509) (lf 1008923978503028822) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 127008023060679) (lf 8560181039900245147660) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 9445795942803289505896) (lf 1974385) (lf 1974385))) (node (node (lf 207182076540174342) (lf 1008916277895102488) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 59927477723173) (lf 98415820537870) (lf 59927477723173) (lf 59927477723173)) (node (lf 16376365269) (lf 9445723835731228196878) (lf 16376365269) (lf 16376365269)) (lf 8658034793)) (node (node (lf 1269787) (lf 900815594260381736) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 1153035865829670992) (lf 2023615) (lf 2023615)) (node (lf 6510338141) (lf 8191246169420499304480) (lf 6510338141) (lf 6510338141)) (lf 70926889590849)) (node (node (lf 87421577519247) (lf 116561655791668) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 8560289124092278980616) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076843046387410583718) (lf 1153035862406725680) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 1135009370343440442) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 9298240000213807661152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309112456) (lf 9445777877827245113356) (lf 127557309112456) (lf 127557309112456)) (lf 17248952529)) (node (node (lf 114908697059465) (lf 6641602571436743295004) (lf 114908697059465) (lf 114908697059465)) (node (lf 11745419407) (lf 98417028497440) (lf 11745419407) (lf 11745419407)) (node (lf 6510272537) (lf 8117306067439661121562) (lf 6510272537) (lf 6510272537)) (lf 2072701)) (node (node (lf 2214830107) (lf 1008922876038610984) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 8707493781512778776584) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 846766893926055972) (lf 8657838161) (lf 8657838161)) (lf 141304224686273)) (node (node (lf 53330676293663) (lf 1080973874617516096) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 9445372553860781031436) (lf 1564735) (lf 1564735)) (node (lf 128108608659625) (lf 8117504244514963456060) (lf 128108608659625) (lf 128108608659625)) (lf 1116976280136253464))) (node (node (node (lf 110512261111943) (lf 123159530569824) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 135798813229064) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 7674584203072756809742) (lf 6375989319) (lf 6375989319)) (lf 2056371)) (node (node (lf 14161207443) (lf 900825489059872796) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446953) (lf 120958292295728) (lf 62126769446953) (lf 62126769446953)) (node (lf 52782799994908) (lf 8117504225823265783834) (lf 52782799994908) (lf 52782799994908)) (lf 141304224522429)) (node (node (lf 4093878285) (lf 8265006130714777223212) (lf 4093878285) (lf 4093878285)) (node (lf 138001394393243) (lf 7674566185375712411656) (lf 138001394393243) (lf 138001394393243)) (node (lf 7181492323) (lf 8560181053094384680996) (lf 7181492323) (lf 7181492323)) (lf 3391797)) (node (node (lf 88521223381137) (lf 9372062987713613070400) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325179) (lf 8117288045344570212364) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052579047833768) (lf 8560226107782356140102) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 774706006990356510))) (node (node (node (lf 122891) (lf 1144046256412147824) (lf 122891) (lf 122891)) (node (lf 1044936279962452104) (lf 98415686320140) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16174948497) (lf 8191201123528620867598) (lf 16174948497) (lf 16174948497)) (lf 16980549845)) (node (node (lf 14429708439) (lf 9298167905236374257692) (lf 14429708439) (lf 14429708439)) (node (lf 846777897163571364) (lf 1062952878165819452) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825498701855) (lf 8707601881097975398432) (lf 69825498701855) (lf 69825498701855)) (lf 17114816703)) (node (node (lf 990895282651873420) (lf 8855464070661142249516) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977629) (lf 1152996279987863560) (lf 35738221977629) (lf 35738221977629)) (node (lf 134705812644005) (lf 936852081955274800) (lf 134705812644005) (lf 134705812644005)) (lf 3359079)) (node (node (lf 1335331) (lf 1135030264822464608) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 936825693676109836) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104396091565) (lf 9445723872015111913552) (lf 139104396091565) (lf 139104396091565)) (lf 109962438246440)))) (node (node (node (node (lf 9463472261) (lf 864790094165835828) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 1080987070099226720) (lf 125906229436579) (lf 125906229436579)) (node (lf 117661167575174) (lf 8191291194421656813580) (lf 117661167575174) (lf 117661167575174)) (lf 70926084186193)) (node (node (lf 2877899257575230226438) (lf 1008922874964869144) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 11611185293) (lf 990890333842407438) (lf 11611185293) (lf 11611185293)) (node (lf 6376054855) (lf 9445795893325266255886) (lf 6376054855) (lf 6376054855)) (lf 9445854497302812360888)) (node (node (lf 3320675157441081655306) (lf 954865386858692648) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 9076653869361316282518) (lf 1153049059969204328) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338129) (lf 8117504229121800667168) (lf 6510338129) (lf 6510338129)) (lf 70926621089889)) (node (node (lf 122608365592731) (lf 9298167918430513791028) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557073053) (lf 9445795890026731372552) (lf 106115557073053) (lf 106115557073053)) (node (lf 66528037642343) (lf 1153042459476590640) (lf 66528037642343) (lf 66528037642343)) (lf 3408255))) (node (node (node (lf 13355901063) (lf 1080969473349779520) (lf 13355901063) (lf 13355901063)) (node (lf 6912532515) (lf 9372081019704308629600) (lf 6912532515) (lf 6912532515)) (node (lf 876635) (lf 7674539167076483022862) (lf 876635) (lf 876635)) (lf 1007733)) (node (node (lf 114909770817677) (lf 954857689471877148) (lf 114909770817677) (lf 114909770817677)) (node (lf 1433743) (lf 1062947929088426016) (lf 1433743) (lf 1433743)) (node (lf 6443155480) (lf 936833390257504282) (lf 6443155480) (lf 6443155480)) (lf 68727329366109)) (node (node (lf 1946378253) (lf 8412724196293774934056) (lf 1946378253) (lf 1946378253)) (node (lf 12416524441) (lf 7674485120582419595272) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 999889283538354212) (lf 141302345490653) (lf 141302345490653)) (lf 9482770506747171700960)) (node (node (lf 432380750814494744) (lf 1008922877649223744) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 8523358271) (lf 7305604284502109274124) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915977) (lf 9445669817824467091516) (lf 136904835915977) (lf 136904835915977)) (lf 783712106733486108))) (node (node (node (lf 110511187370117) (lf 138552693358716) (lf 110511187370117) (lf 110511187370117)) (node (lf 89464347826477860678582280) (lf 936823497270362120) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 62128917192783) (lf 9445471634152094990350) (lf 62128917192783) (lf 62128917192783)) (lf 9224480056518695862450)) (node (node (lf 1879244818) (lf 116561655595036) (lf 1879244818) (lf 1879244818)) (node (lf 434227) (lf 127555362160688) (lf 434227) (lf 434227)) (node (lf 15101305045) (lf 9445669799132769419290) (lf 15101305045) (lf 15101305045)) (lf 9445872513900345000124)) (node (node (lf 88521223397517) (lf 9371810775139363586092) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 738665108900970504) (lf 1548349) (lf 1548349)) (node (lf 126459139874978) (lf 8560226089090658467876) (lf 126459139874978) (lf 126459139874978)) (lf 3359031)) (node (node (lf 123705863938193) (lf 125358554284132) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 9445453618654073847820) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 8560280150977884684358) (lf 1941613) (lf 1941613)) (lf 963857191340261406))) (node (node (node (lf 2952896522) (lf 7084252369413516525592) (lf 2952896522) (lf 2952896522)) (node (lf 11678351522) (lf 936847138179645452) (lf 11678351522) (lf 11678351522)) (node (lf 132506252353681) (lf 8117459183229922230286) (lf 132506252353681) (lf 132506252353681)) (lf 16443416757)) (node (node (lf 2214797321) (lf 9298275991627431346204) (lf 2214797321) (lf 2214797321)) (node (lf 516153) (lf 1112510067527876678) (lf 516153) (lf 516153)) (node (lf 4649011904371877330974) (lf 990879885126139936) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 70927023841401)) (node (node (lf 52229017165851) (lf 9372026947921477763116) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311901) (lf 9445579717244617195528) (lf 68723839311901) (lf 68723839311901)) (node (lf 1062977070778040484) (lf 1062952873400696880) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539303)) (node (node (lf 1351843) (lf 1117018065336205412) (lf 1351843) (lf 1351843)) (node (lf 141300197728417) (lf 1062926485121531916) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906676909) (lf 8707908152260916215888) (lf 15906676909) (lf 15906676909)) (lf 1080956279210246184))))) (node (node (node (node (node (lf 155655) (lf 109962706681900) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 1144040762612105318) (lf 29140078338083) (lf 29140078338083)) (node (lf 1153027620231119008) (lf 8191201122429109239820) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17114734767) (lf 9445732885811436437596) (lf 17114734767) (lf 17114734767))) (node (node (lf 95118293082253) (lf 7084360455804573614104) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350181) (lf 1112511163147206668) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 8191291195521168441358) (lf 14430134419) (lf 14430134419)) (lf 974935)) (node (node (lf 101715631349897) (lf 1117009266424610846) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515671) (lf 1153030368271532102) (lf 1515671) (lf 1515671)) (node (lf 140202699579551) (lf 7305757417884556427296) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808609)) (node (node (lf 105014166282395) (lf 1144024268192858158) (lf 105014166282395) (lf 105014166282395)) (node (lf 4575080794195117834268) (lf 8117504215927661133832) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 13208400238713586335782) (lf 1044943972181000240) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375481))) (node (node (node (lf 4764803079) (lf 864793392700719162) (lf 4764803079) (lf 4764803079)) (node (lf 125905424130181) (lf 1135033564162654310) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147913) (lf 8560280119092047478796) (lf 128106595147913) (lf 128106595147913)) (lf 62129454063665)) (node (node (lf 95667176464518) (lf 7895918118056491204636) (lf 95667176464518) (lf 95667176464518)) (node (lf 103915460010125) (lf 806232304564568090) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976533143) (lf 7674566195271317061658) (lf 122609976533143) (lf 122609976533143)) (lf 8389615675)) (node (node (lf 102815008776339) (lf 1008916278968844328) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705081) (lf 630578717843881992) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329633) (lf 8191345248612301635616) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002353)) (node (node (lf 8191210140627843104918) (lf 1080973874214862906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971869) (lf 6936615359831718608908) (lf 139100905971869) (lf 139100905971869)) (node (lf 66527500738601) (lf 1153051255569743920) (lf 66527500738601) (lf 66527500738601)) (lf 810731505474502680))) (node (node (node (lf 2684428294) (lf 123158725263456) (lf 2684428294) (lf 2684428294)) (node (lf 15503515811) (lf 9372081032898448162936) (lf 15503515811) (lf 15503515811)) (node (lf 1941725) (lf 7305631307199385174030) (lf 1941725) (lf 1941725)) (lf 2007267)) (node (node (lf 936836693155233928) (lf 900815593455075356) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 62125695688749) (lf 1062947929356861476) (lf 62125695688749) (lf 62125695688749)) (node (lf 8255152219) (lf 1153006175592513562) (lf 8255152219) (lf 8255152219)) (lf 114852675792886373586534460)) (node (node (lf 51131384569883) (lf 9372080988917983051816) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104751533025091634) (lf 7674539163777948139528) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345474209) (lf 7674692301558441803812) (lf 141302345474209) (lf 141302345474209)) (lf 9482761497348356702400)) (node (node (lf 123705863954589) (lf 9298167925027583557696) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341855) (lf 8707556834106585333772) (lf 8523341855) (lf 8523341855)) (node (lf 136904835899561) (lf 8707863105269526151228) (lf 136904835899561) (lf 136904835899561)) (lf 1008892088102420508))) (node (node (node (lf 6198790635083801870468) (lf 1117015862554853472) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 1153019920025387016) (lf 128105521160357) (lf 128105521160357)) (node (lf 61579094270030) (lf 999877188910448654) (lf 61579094270030) (lf 61579094270030)) (lf 8389566565)) (node (node (lf 10268893331) (lf 1080980469271363612) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 936852081955274803) (lf 1466531) (lf 1466531)) (node (lf 14832803997) (lf 8707863086577828479002) (lf 14832803997) (lf 14832803997)) (lf 14093889002893577470014)) (node (node (lf 103914654638221) (lf 1026937274816561196) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504365) (lf 846751500763267080) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258149) (lf 8707854084876131860516) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 123708011454609) (lf 1008923977697722454) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 8117306059743079727116) (lf 70922862469153) (lf 70922862469153)) (node (lf 504463088763568172) (lf 9445732873716808532038) (lf 504463088763568172) (lf 504463088763568172)) (lf 1134993977180651550)))) (node (node (node (node (lf 1106053) (lf 1080958478233501740) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1135043458961997944) (lf 55528894341157) (lf 55528894341157)) (node (lf 47284235067398) (lf 7674737324360576057356) (lf 47284235067398) (lf 47284235067398)) (node (lf 16108011694) (lf 8707908159957497610334) (lf 16108011694) (lf 16108011694))) (node (node (lf 774704907479523460) (lf 9298023787849274884120) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59927477755949) (lf 1153019920293822476) (lf 59927477755949) (lf 59927477755949)) (node (lf 134155184283858) (lf 8191345238716696985614) (lf 134155184283858) (lf 134155184283858)) (lf 2023639)) (node (node (lf 101165338640520) (lf 7084324435803647606824) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466519) (lf 1044949474772582480) (lf 1466519) (lf 1466519)) (node (lf 1144037465621446814) (lf 9445579730438756728864) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023611969)) (node (node (lf 105014166282383) (lf 8265006135112823734324) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399665325) (lf 8191345235418162102280) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638257831) (lf 999913472794427440) (lf 15638257831) (lf 15638257831)) (lf 3539321))) (node (node (node (lf 9597689991) (lf 1026922979286351930) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 8855464093750886432854) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249747592) (lf 8707863078881247084556) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16175177937)) (node (node (lf 88520417992845) (lf 900812294920142876) (lf 88520417992845) (lf 88520417992845)) (node (lf 1433647) (lf 1112511164086730778) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 738675004505620506) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980598971)) (node (node (lf 102265051635858) (lf 1117002670025932840) (lf 102265051635858) (lf 102265051635858)) (node (lf 12953526453) (lf 8117197971152999383048) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 9445732852826087604256) (lf 70925010313297) (lf 70925010313297)) (lf 141304358904001)) (node (node (lf 1318945) (lf 116561655889984) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 8190993956846249820172) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 540493534982864936) (lf 8560181066288524214332) (lf 540493534982864936) (lf 540493534982864936)) (lf 1008889889079164952))) (node (node (node (lf 110510650499207) (lf 136352864796792) (lf 110510650499207) (lf 110510650499207)) (node (lf 1384489) (lf 806232303356608520) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 738668407435853838) (lf 5436465223) (lf 5436465223)) (lf 2023635)) (node (node (lf 221203) (lf 900818891990007836) (lf 221203) (lf 221203)) (node (lf 35737416605737) (lf 108863664209968) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725718605853) (lf 7674737332057157451802) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719069)) (node (node (lf 33537319477261) (lf 9297969755648862617644) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528627387) (lf 6051252706886319079432) (lf 138001528627387) (lf 138001528627387)) (node (lf 9445746397716005126304) (lf 9445579732637779984420) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457321)) (node (node (lf 106113677910161) (lf 9298239982621621616704) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114341567) (lf 6936696424625011425292) (lf 17114341567) (lf 17114341567)) (node (lf 9150666052579048063176) (lf 9445795918614033694780) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 1134992877669023772))) (node (node (node (lf 7379454317793767399558) (lf 1117018061578109028) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044936279962468516) (lf 1112467182681440268) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027399313) (lf 7305757407988951777294) (lf 14027399313) (lf 14027399313)) (lf 16712114405)) (node (node (lf 10671546515) (lf 8412724189696705167388) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593337380) (lf 999902483382517820) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 7674584212968361459744) (lf 1826911) (lf 1826911)) (lf 17249067199)) (node (node (lf 990879889489084556) (lf 8855446056262632734764) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860077) (lf 999873890375565320) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474425509) (lf 9445732855025110859812) (lf 128108474425509) (lf 128108474425509)) (lf 3408215)) (node (node (lf 8265006124671624773776) (lf 1026943873765376096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288176160) (lf 9445471633052583362572) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16175177957) (lf 8191345275000580702288) (lf 16175177957) (lf 16175177957)) (lf 810740301567524904)))) (node (node (node (node (lf 1335431) (lf 1008901983707070510) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 1026938377012543574) (lf 95119098552483) (lf 95119098552483)) (node (lf 118210990497927) (lf 8707754992490189996044) (lf 118210990497927) (lf 118210990497927)) (lf 70926084186217)) (node (node (lf 351297264616030214) (lf 1117002668952191000) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 59926403915789) (lf 846775145766289422) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 8707863079980758712334) (lf 1761367) (lf 1761367)) (lf 113643749955258445950943288)) (node (node (lf 32437673631771) (lf 7084360464600666636328) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 1153042462899437660) (lf 1368215) (lf 1368215)) (node (lf 53332690051153) (lf 8560181050895361425440) (lf 53332690051153) (lf 53332690051153)) (lf 70926889525345)) (node (node (lf 122606218076311) (lf 1144024268595511348) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557138605) (lf 8707863076682223829000) (lf 106115557138605) (lf 106115557138605)) (node (lf 1908841) (lf 999920069864292400) (lf 1908841) (lf 1908841)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 109964048859200) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113757855876) (lf 9372026976508780085344) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 9445795892225754628108) (lf 745551) (lf 745551)) (lf 141303419347177)) (node (node (lf 114909770817679) (lf 6862963500321660567580) (lf 114909770817679) (lf 114909770817679)) (node (lf 1433767) (lf 87968916570144) (lf 1433767) (lf 1433767)) (node (lf 8120885273) (lf 8707601877799440515098) (lf 8120885273) (lf 8120885273)) (lf 70926889492573)) (node (node (lf 18143888236557) (lf 1026937274548125736) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 9445363544462503018504) (lf 12953526441) (lf 12953526441)) (node (lf 6510223393) (lf 891802890870849572) (lf 6510223393) (lf 6510223393)) (lf 141304224555201)) (node (node (lf 53330676293661) (lf 1117002671636545600) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 5903651734897633214476) (lf 4362592315) (lf 4362592315)) (node (lf 136905372803303) (lf 8191291220809935880252) (lf 136905372803303) (lf 136905372803303)) (lf 711654512695427100))) (node (node (node (lf 84122371432581) (lf 125358553825380) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128457) (lf 846775145363636232) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302181903) (lf 8117306060842591354894) (lf 5302181903) (lf 5302181903)) (lf 1859795)) (node (node (lf 14161240211) (lf 8412580074508629049372) (lf 14161240211) (lf 14161240211)) (node (lf 504430099387744296) (lf 120954265763888) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 558499136593936412) (lf 8191291202118238208026) (lf 558499136593936412) (lf 558499136593936412)) (lf 139104664527037)) (node (node (lf 6241361933) (lf 8855301941074556616748) (lf 6241361933) (lf 6241361933)) (node (lf 138001528610971) (lf 8117288043145546956808) (lf 138001528610971) (lf 138001528610971)) (node (lf 477437642305986594) (lf 8707755005684329529380) (lf 477437642305986594) (lf 477437642305986594)) (lf 3424565)) (node (node (lf 106113677893785) (lf 9372081002112122585152) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 8191075021639542636556) (lf 12819226783) (lf 12819226783)) (node (lf 9150666052578913616040) (lf 8707800060372300988486) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 783713206245113886))) (node (node (node (lf 221195) (lf 1135043455203901560) (lf 221195) (lf 221195)) (node (lf 11745468579) (lf 846775145632071692) (lf 11745468579) (lf 11745468579)) (node (lf 132506252353737) (lf 8707709957593427836942) (lf 132506252353737) (lf 132506252353737)) (lf 16980549813)) (node (node (lf 14429642887) (lf 9371954881531346681884) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 936857586157355078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 846764694902800416) (lf 69825364418591) (lf 69825364418591)) (lf 17114587327)) (node (node (lf 990895282853224588) (lf 9150611975841031946284) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311925) (lf 7674692286165279014920) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079461) (lf 990895278289027120) (lf 134706081079461) (lf 134706081079461)) (lf 3408231)) (node (node (lf 2617548835) (lf 1144037464077221984) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744801) (lf 990868890009862156) (lf 141300197744801) (lf 141300197744801)) (node (lf 16175177901) (lf 8560289163674697580624) (lf 16175177901) (lf 16175177901)) (lf 1008898685172187176)))) (node (node (node (node (lf 11074084997) (lf 109963243552820) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 1117015867118256224) (lf 99517413531813) (lf 99517413531813)) (node (lf 126457260597382) (lf 8560226075896518934540) (lf 126457260597382) (lf 126457260597382)) (lf 70926084186161)) (node (node (lf 87420906365063) (lf 1026937273474383896) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906218149) (lf 1112510063769780238) (lf 15906218149) (lf 15906218149)) (node (lf 103367511432038389123694614) (lf 6051252716781923729434) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1153058410315284664)) (node (node (lf 3320675158540593283082) (lf 8265006128515753967656) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 1515577) (lf 5239505895649074839560) (lf 1515577) (lf 1515577)) (node (lf 8657838175) (lf 8191291205416773091360) (lf 8657838175) (lf 8657838175)) (lf 70926621089857)) (node (node (lf 122606218043535) (lf 900825491073138746) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 5682236762817187397644) (lf 139101174472877) (lf 139101174472877)) (node (lf 62129454243881) (lf 1044957166320730160) (lf 62129454243881) (lf 62129454243881)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 1116998270368809024) (lf 13356032135) (lf 13356032135)) (node (lf 6912598055) (lf 9150666049822886068324) (lf 6912598055) (lf 6912598055)) (node (lf 58280156708874) (lf 8117261024846317568014) (lf 58280156708874) (lf 58280156708874)) (lf 1007715)) (node (node (lf 114909770817673) (lf 8264916049926136627228) (lf 114909770817673) (lf 114909770817673)) (node (lf 11745419407) (lf 98417296932900) (lf 11745419407) (lf 11745419407)) (node (lf 8053768216) (lf 990876586591256602) (lf 8053768216) (lf 8053768216)) (lf 68726792364093)) (node (node (lf 4093878299) (lf 8855446054063609479208) (lf 4093878299) (lf 4093878299)) (node (lf 16711622825) (lf 8117206978352254140424) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 1044925280483147812) (lf 123710025212065) (lf 123710025212065)) (lf 9482770506747171700928)) (node (node (lf 432380750814478360) (lf 1135023667215827008) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 4228341791) (lf 7674539165976971395084) (lf 4228341791) (lf 4228341791)) (node (lf 136904835915945) (lf 8191345264005464424508) (lf 136904835915945) (lf 136904835915945)) (lf 810733704497758236))) (node (node (node (lf 92919001391241) (lf 1008923973939626070) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 1112503466297262088) (lf 92919941079177) (lf 92919941079177)) (node (lf 61579094270030) (lf 846754799298150414) (lf 61579094270030) (lf 61579094270030)) (lf 2007157)) (node (node (lf 3489857554) (lf 1008916278163537948) (lf 3489857554) (lf 3489857554)) (node (lf 483379) (lf 135805256138800) (lf 483379) (lf 483379)) (node (lf 139103322218709) (lf 8191345245313766752282) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513899808129212)) (node (node (lf 103914654638235) (lf 116561655726124) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 7674584199774221926408) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 8707800041680603316260) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 123708011454621) (lf 131955624050800) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 738667307924226060) (lf 35738356162593) (lf 35738356162593)) (node (lf 68727060930667) (lf 8707854103567829532742) (lf 68727060930667) (lf 68727060930667)) (lf 1008893187614048286))) (node (node (node (lf 24191134965770) (lf 954848893110288408) (lf 24191134965770) (lf 24191134965770)) (node (lf 12483674284) (lf 1112503466565697548) (lf 12483674284) (lf 12483674284)) (node (lf 1080987069898621072) (lf 8560181040999756775438) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 9298276040562678857908)) (node (node (lf 270361) (lf 954855490582806558) (lf 270361) (lf 270361)) (node (lf 93696104730989123072213014) (lf 1112511167039520838) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 4649011904371608895518) (lf 999887084515098656) (lf 4649011904371608895518) (lf 4649011904371608895518)) (lf 70927023841393)) (node (node (lf 52229017165839) (lf 9298276000423524368428) (lf 52229017165839) (lf 52229017165839)) (node (lf 33538661785629) (lf 7674737322161552801800) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099005867797004452) (lf 1153024867290284080) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3482023)) (node (node (lf 15235063971) (lf 1135032463845720164) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695649) (lf 1152998479011119116) (lf 141300197695649) (lf 141300197695649)) (node (lf 16980484269) (lf 9445777915210640457808) (lf 16980484269) (lf 16980484269)) (lf 1116985076229275688))))) (node (node (node (node (node (lf 286727) (lf 116559776448556) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 1117024662405972080) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620096901280) (lf 8560136003903971360780) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 17114652847) (lf 8707908158857985982556) (lf 17114652847) (lf 17114652847))) (node (node (lf 10537279629) (lf 900818891721572376) (lf 10537279629) (lf 10537279629)) (node (lf 26941055082509) (lf 1044933529236733964) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661972979858) (lf 8560226076996030562318) (lf 117661972979858) (lf 117661972979858)) (lf 2040055)) (node (node (lf 828750302635278472) (lf 8855446048566051340318) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023609) (lf 990906279244038224) (lf 2023609) (lf 2023609)) (node (lf 139653010940118) (lf 7674692299359418548256) (lf 139653010940118) (lf 139653010940118)) (lf 70927023808577)) (node (node (lf 122606352326811) (lf 7084387492795500675124) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 8191291192222633558024) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400238163494748198) (lf 1062958370958917680) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408249))) (node (node (node (lf 4764852231) (lf 109963646206010) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 1117024663211278448) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035209) (lf 8707854071681992327180) (lf 128107132035209) (lf 128107132035209)) (lf 70926083956785)) (node (node (lf 95668115996815) (lf 8264852999531353325596) (lf 95668115996815) (lf 95668115996815)) (node (lf 130304812884133) (lf 98416625844250) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951430) (lf 8117288053041151606810) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8523833403)) (node (node (lf 837756402579759250) (lf 1026930677478359080) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 6936606350433440595976) (lf 3825541145) (lf 3825541145)) (node (lf 6510321745) (lf 8560280130087163756576) (lf 6510321745) (lf 6510321745)) (lf 141304359002337)) (node (node (lf 8191210140627843104910) (lf 1117002671233892410) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905906333) (lf 7305550241306580729868) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642281) (lf 7674737350748855124028) (lf 66528037642281) (lf 66528037642281)) (lf 864774701003046936))) (node (node (node (lf 2684551177) (lf 125357748519012) (lf 2684551177) (lf 2684551177)) (node (lf 11745419399) (lf 806221308240166920) (lf 11745419399) (lf 11745419399)) (node (lf 1810573) (lf 7674566188674247294990) (lf 1810573) (lf 1810573)) (lf 2007251)) (node (node (lf 936836693155217544) (lf 8264925057125391384604) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737416622121) (lf 1153019921904435236) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869851) (lf 7674692296060883664922) (lf 6241869851) (lf 6241869851)) (lf 141304224768221)) (node (node (lf 2214830093) (lf 6862999537914772619308) (lf 2214830093) (lf 2214830093)) (node (lf 94905178124558541550665754) (lf 8117261021547782684680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345375905) (lf 8117414159328276348964) (lf 141302345375905) (lf 141302345375905)) (lf 3547567)) (node (node (lf 88521357598865) (lf 9371954901322555981888) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575611) (lf 9445426597056309575692) (lf 12953575611) (lf 12953575611)) (node (lf 128108474212521) (lf 9445732868219250393148) (lf 128108474212521) (lf 128108474212521)) (lf 1026906486611935260))) (node (node (node (lf 7379382255801213173892) (lf 1135030261064368224) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 639588116323221516) (lf 128104447385737) (lf 128104447385737)) (node (lf 7516979281) (lf 1044913185855242254) (lf 7516979281) (lf 7516979281)) (lf 8389566517)) (node (node (lf 10671562903) (lf 1135023664799907868) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 936852088599216188) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 9445732849527552720922) (lf 139103053717661) (lf 139103053717661)) (lf 14093889002893308837950)) (node (node (lf 121508719763613) (lf 1080980470345105452) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504349) (lf 891787497708060680) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 9445723847825856102436) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 7084274890716363292816) (lf 1117010368754810966) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96716463925156082222497824) (lf 8191093036038052151308) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 558507933760831532) (lf 8707908146763358076998) (lf 558507933760831532) (lf 558507933760831532)) (lf 1144001176435408926)))) (node (node (node (node (lf 1204357) (lf 1135001673762045996) (lf 1204357) (lf 1204357)) (node (lf 450384154677518370) (lf 1144050658216755320) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 56080328089606) (lf 8117459182130410602508) (lf 56080328089606) (lf 56080328089606)) (node (lf 17047617710) (lf 9445777922907221852254) (lf 17047617710) (lf 17047617710))) (node (node (lf 1171471) (lf 116561655562264) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 806232303759261710) (lf 59926672416781) (lf 59926672416781)) (node (lf 16376307922) (lf 8560280120191559106574) (lf 16376307922) (lf 16376307922)) (lf 2039929)) (node (node (lf 828750302635278472) (lf 900814494748737576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564839) (lf 1062963873282097232) (lf 1564839) (lf 1564839)) (node (lf 139652943757470) (lf 7674737335355692335136) (lf 139652943757470) (lf 139652943757470)) (lf 70926889590897)) (node (node (lf 122606352326799) (lf 8412580087702768582708) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399665309) (lf 8707854069482969071624) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007367) (lf 1044949469739221040) (lf 15504007367) (lf 15504007367)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 1080966174814896186) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 8855464099248444571744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127556839325832) (lf 9445732841830971326476) (lf 127556839325832) (lf 127556839325832)) (lf 17248952553)) (node (node (lf 114908697059469) (lf 8264898035527627112476) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189316623) (lf 806234503990509600) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 7305649328194964455450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816699)) (node (node (lf 102265185853586) (lf 1144024267790204968) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416622761) (lf 8190984947447971807240) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 8707908125872637149216) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751809)) (node (node (lf 35736342749213) (lf 1008916280579457088) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 8559928838321111941132) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132506789404901) (lf 8707755018878469062716) (lf 132506789404901) (lf 132506789404901)) (lf 1026904287588679704))) (node (node (node (lf 92919001325703) (lf 138551888052348) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 806234502379896840) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 6936714440123032567822) (lf 6376005711) (lf 6376005711)) (lf 2056419)) (node (node (lf 679955) (lf 7084387479601361141788) (lf 679955) (lf 679955)) (node (lf 62125695672361) (lf 114361222430768) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057693) (lf 8117459189826991996954) (lf 68725987057693) (lf 68725987057693)) (lf 141304224653533)) (node (node (lf 51129505521677) (lf 7084387488397454164012) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107355) (lf 720650710391455752) (lf 12685107355) (lf 12685107355)) (node (lf 1153045214430625952) (lf 7674737337554715590692) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3522857)) (node (node (lf 123705863954577) (lf 9372026958916594040896) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325103) (lf 7305631306099873546252) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063144) (lf 8117504250012521594950) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 1144000076923781148))) (node (node (node (lf 7379454317793767399556) (lf 1117024658647875696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 806232303625043980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079633) (lf 7674692289463813898254) (lf 16175079633) (lf 16175079633)) (lf 16712114389)) (node (node (lf 14429642899) (lf 8855446047466539712540) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 1112511166368432188) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 8117306070738196004896) (lf 69825498701911) (lf 69825498701911)) (lf 141304358756543)) (node (node (lf 990895282853224602) (lf 9298167914032467279916) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860061) (lf 1044909887320358920) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681061) (lf 8707908128071660404772) (lf 130307497681061) (lf 130307497681061)) (lf 3391845)) (node (node (lf 8265006124671624741008) (lf 1080987069293920352) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268019740704) (lf 846753699786522636) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507057823917) (lf 8560280156475442823248) (lf 132507057823917) (lf 132507057823917)) (lf 837761899331797032)))) (node (node (node (node (lf 1335443) (lf 1080959577745129518) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 1117010369560117334) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044231) (lf 9445624755439914237964) (lf 127008023044231) (lf 127008023044231)) (lf 62129722695761)) (node (node (lf 351306060709052422) (lf 1144024266716463128) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 59927477723149) (lf 936847138313863182) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376054867) (lf 9445732842930482954254) (lf 6376054867) (lf 6376054867)) (lf 141303956185273)) (node (node (lf 3320549056651515281418) (lf 900818892795314216) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 2023591) (lf 1153057309192093790) (lf 2023591) (lf 2023591)) (node (lf 70925010329693) (lf 8707755003485306273824) (lf 70925010329693) (lf 70925010329693)) (lf 70926889525313)) (node (node (lf 105014032031887) (lf 1026937275353432116) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 9445732839631948070920) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500755045) (lf 1044956066809086000) (lf 66527500755045) (lf 66527500755045)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1008911879311720512) (lf 11208351879) (lf 11208351879)) (node (lf 3154452519) (lf 9298276029010826690656) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 5903651735997144842254) (lf 876623) (lf 876623)) (lf 141303419314385)) (node (node (lf 88520417976457) (lf 7084324429206577840156) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819226767) (lf 846775146974248992) (lf 12819226767) (lf 12819226767)) (node (lf 8120967193) (lf 846761396367917082) (lf 8120967193) (lf 8120967193)) (lf 70926889492541)) (node (node (lf 33537319477275) (lf 1117009267095699496) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 5903597689503081414664) (lf 12953526425) (lf 12953526425)) (node (lf 8657838113) (lf 936838887815643172) (lf 8657838113) (lf 8657838113)) (lf 141303956250817)) (node (node (lf 432363708182921240) (lf 1135017070146060352) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 4362592303) (lf 693631311650439180) (lf 4362592303) (lf 4362592303)) (node (lf 132506789404873) (lf 8560226102284798001212) (lf 132506789404873) (lf 132506789404873)) (lf 756690508969213980))) (node (node (node (lf 110510650499205) (lf 131955623592048) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347826477860678582308) (lf 936823494652878856) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6375989263) (lf 8560027918612425900046) (lf 6375989263) (lf 6375989263)) (lf 1859763)) (node (node (lf 945853788618670227) (lf 8855301932278463594524) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 504438345926295596) (lf 135804450734128) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 68175962783772) (lf 8560226083593100328986) (lf 68175962783772) (lf 68175962783772)) (lf 9445872513900345131228)) (node (node (lf 6241624093) (lf 9150449846254446313516) (lf 6241624093) (lf 6241624093)) (node (lf 16845856923) (lf 8191075019440519381000) (lf 16845856923) (lf 16845856923)) (node (lf 15504023779) (lf 8117504231320823922724) (lf 15504023779) (lf 15504023779)) (lf 3473717)) (node (node (lf 123705863938201) (lf 117661972889686) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325167) (lf 8560009903114404757516) (lf 17114325167) (lf 17114325167)) (node (lf 7315742819) (lf 9445669823322025230406) (lf 7315742819) (lf 7315742819)) (lf 864777999537930270))) (node (node (node (lf 1155085) (lf 1144050654458658936) (lf 1155085) (lf 1155085)) (node (lf 12550791341) (lf 891811141905858572) (lf 12550791341) (lf 12550791341)) (node (lf 123709085524113) (lf 9445579720543152078862) (lf 123709085524113) (lf 123709085524113)) (lf 16443547861)) (node (node (lf 7895918115861830975622) (lf 9150666010240467468316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098981675520925874) (lf 1112503470458011718) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 4649011904371877396558) (lf 891800691847594016) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 9298185928430976794668) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 8191201120230085984264) (lf 35738221912093) (lf 35738221912093)) (node (lf 1099008067021611234) (lf 999902477677985840) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3424615)) (node (node (lf 10699552943005363372067) (lf 1035953272043389028) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557171361) (lf 999876089398820876) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980484325) (lf 8707863116264642429008) (lf 16980484325) (lf 16980484325)) (lf 1026913083681701928)))) (node (node (node (node (lf 11074117765) (lf 1080962876280012852) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 1135030265627770976) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200121478) (lf 8707800028486463782924) (lf 126458200121478) (lf 126458200121478)) (lf 62129722499121)) (node (node (lf 96216999387271) (lf 1080980469002928152) (lf 96216999387271) (lf 96216999387271)) (node (lf 12684992653) (lf 1044933529370951694) (lf 12684992653) (lf 12684992653)) (node (lf 122609976631495) (lf 720660605996105754) (lf 122609976631495) (lf 122609976631495)) (lf 1121531563521933496)) (node (node (lf 87421711769747) (lf 9150449844055423057960) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543157) (lf 5682227753418909384712) (lf 4362543157) (lf 4362543157)) (node (lf 6510338081) (lf 8560226086891635212320) (lf 6510338081) (lf 6510338081)) (lf 70926620958785)) (node (node (lf 122608365592719) (lf 8412580091001303466042) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472861) (lf 5903597691702104670220) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500754985) (lf 1062971565098647600) (lf 66527500754985) (lf 66527500754985)) (lf 3539327))) (node (node (node (lf 1122313) (lf 1135012668878323776) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 9298276037806919712880) (lf 11342766243) (lf 11342766243)) (node (lf 1810641) (lf 8707556835206096961550) (lf 1810641) (lf 1810641)) (lf 111830139851395718072385586)) (node (node (lf 720655664502898824) (lf 8412490002516081475612) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12819226767) (lf 846775147242684452) (lf 12819226767) (lf 12819226767)) (node (lf 8053850136) (lf 999883785980215322) (lf 8053850136) (lf 8053850136)) (lf 114852675792889672658419772)) (node (node (lf 6241361947) (lf 9298167911833444024360) (lf 6241361947) (lf 6241361947)) (node (lf 16711622809) (lf 8707502788712033533960) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490641) (lf 1062939679261065252) (lf 141302345490641) (lf 141302345490641)) (lf 9482770506747171569856)) (node (node (lf 88521357631641) (lf 8412724209487914467392) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 8117261023746805940236) (lf 8523341883) (lf 8523341883)) (node (lf 128108608430249) (lf 8560280145480326545468) (lf 128108608430249) (lf 128108608430249)) (lf 864776900026302492))) (node (node (node (lf 110511187435657) (lf 1144031962760986710) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 1044933528968298504) (lf 128104447402149) (lf 128104447402149)) (node (lf 6443114574) (lf 891790796242944014) (lf 6443114574) (lf 6443114574)) (lf 8389599349)) (node (node (lf 3489890322) (lf 1135017067730141212) (lf 3489890322) (lf 3489890322)) (node (lf 417827) (lf 129754385449008) (lf 417827) (lf 417827)) (node (lf 16980386013) (lf 8560280126788628873242) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 121506840682651) (lf 1008916279237279788) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 8117306057544056471560) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258211) (lf 9445669804630327558180) (lf 7047258211) (lf 7047258211)) (lf 3359035)) (node (node (lf 106113677861009) (lf 136353670561912) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221944865) (lf 6936714439023520940044) (lf 35738221944865) (lf 35738221944865)) (node (lf 68726792478765) (lf 9445723866517553774662) (lf 68726792478765) (lf 68726792478765)) (lf 1026907586123563038))) (node (node (node (lf 24191134965770) (lf 8264843990133075312664) (lf 24191134965770) (lf 24191134965770)) (node (lf 12483657890) (lf 990890333708189708) (lf 12483657890) (lf 12483657890)) (node (lf 49483795292178) (lf 8707754993589701623822) (lf 49483795292178) (lf 49483795292178)) (lf 991351)) (node (node (lf 204809) (lf 8412490003615593103390) (lf 204809) (lf 204809)) (node (lf 1515699) (lf 1112516664597741638) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 1044923081459892256) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841377)) (node (node (lf 52228882915343) (lf 9372062976718496792620) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 8191246156226359771144) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008066820260004) (lf 936857579513495600) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391859)) (node (node (lf 1368227) (lf 1144039663100477540) (lf 1368227) (lf 1368227)) (node (lf 869299194305118368) (lf 7305757406889440149516) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135039063399366828) (lf 9445795929609149972560) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 1134999474738790440))))) (node (node (node (node (node (lf 286739) (lf 1008900884195442732) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1135039060915486832) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 8707709956493916209164) (lf 1630279) (lf 1630279)) (node (lf 17047617766) (lf 9445777921807710224476) (lf 17047617766) (lf 17047617766))) (node (node (lf 11611021453) (lf 954862087250018328) (lf 11611021453) (lf 11611021453)) (node (lf 59926672416805) (lf 1062947927746248716) (lf 59926672416805) (lf 59926672416805)) (node (lf 134155184283858) (lf 8707800029585975410702) (lf 134155184283858) (lf 134155184283858)) (lf 2089207)) (node (node (lf 87971199107208) (lf 8855464062964560855070) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564851) (lf 1112510068198965328) (lf 1564851) (lf 1564851)) (node (lf 123160269340830) (lf 8117414157129253093408) (lf 123160269340830) (lf 123160269340830)) (lf 70927023743073)) (node (node (lf 88521357582479) (lf 9297996781644673400884) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 8560226073697495678984) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638257891) (lf 1153030364848504880) (lf 15638257891) (lf 15638257891)) (lf 3449251))) (node (node (node (lf 4764917767) (lf 116560715972666) (lf 4764917767) (lf 4764917767)) (node (lf 125906229436549) (lf 1135043459767304312) (lf 125906229436549) (lf 125906229436549)) (node (lf 127557309112518) (lf 9445723834631716569100) (lf 127557309112518) (lf 127557309112518)) (lf 16175177961)) (node (node (lf 95668115988614) (lf 9371657643955939688476) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812884109) (lf 135800021188634) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553951382) (lf 8560009910810986151962) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8255266875)) (node (node (lf 86871888846994) (lf 1035937876733116456) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120639529) (lf 7305541231908302716936) (lf 8120639529) (lf 8120639529)) (node (lf 8657838173) (lf 8707854082677108604960) (lf 8657838173) (lf 8657838173)) (lf 141304359002305)) (node (node (lf 8191210140627843072142) (lf 1144024268998164538) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7084401006900703232156) (lf 7674485122781442850828) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 540493534982881380) (lf 8117459208518689669180) (lf 540493534982881380) (lf 540493534982881380)) (lf 109961364504600))) (node (node (node (lf 84122371432583) (lf 126457260146790) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503581351) (lf 1112466082901360648) (lf 15503581351) (lf 15503581351)) (node (lf 1941645) (lf 8117288046444081840142) (lf 1941645) (lf 1941645)) (lf 2007219)) (node (node (lf 1204243) (lf 6862999529118679597084) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 103366105989168) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376087579) (lf 8117414153830718210074) (lf 6376087579) (lf 6376087579)) (lf 139105067180221)) (node (node (lf 4093911069) (lf 7084360466799689891884) (lf 4093911069) (lf 4093911069)) (node (lf 12819341499) (lf 8191047997842755108872) (lf 12819341499) (lf 12819341499)) (node (lf 1153045214564942032) (lf 8191201135623248773156) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457315)) (node (node (lf 106113677910169) (lf 8855464081656258527296) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 6051252709085342334988) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803273) (lf 8707908141265799938108) (lf 136905372803273) (lf 136905372803273)) (lf 1080949682140479516))) (node (node (node (lf 7379454313395251101828) (lf 1144037460319125600) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 806222408020246540) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101206729) (lf 1062927584633159694) (lf 15101206729) (lf 15101206729)) (lf 7852564533)) (node (node (lf 10268893319) (lf 8265105201110486532124) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 936852084572684348) (lf 1482805) (lf 1482805)) (node (lf 16980353181) (lf 9445795899922336022554) (lf 16980353181) (lf 16980353181)) (lf 17249067259)) (node (node (lf 121508719730829) (lf 1135023665873649708) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 936823494652854280) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 8560289139485441769508) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 8264866511433774596240) (lf 1135024767264325718) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96718788228421268288241712) (lf 8560027917512914272268) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 558506284292014124) (lf 9445777909713082318918) (lf 558506284292014124) (lf 558506284292014124)) (lf 774711504548495400)))) (node (node (node (node (lf 1335429) (lf 864786795630952494) (lf 1335429) (lf 1335429)) (node (lf 450388552724029474) (lf 1144052857240010876) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 459414446226857990) (lf 8191246158425383026700) (lf 459414446226857990) (lf 459414446226857990)) (node (lf 17047535790) (lf 9445795937305731367006) (lf 17047535790) (lf 17047535790))) (node (node (lf 43433863667727) (lf 963880281621315608) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538124849165) (lf 806234502782550030) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283858) (lf 8707854072781503954958) (lf 134155184283858) (lf 134155184283858)) (lf 8121131113)) (node (node (lf 101165808427144) (lf 8412490009113151242280) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564823) (lf 1112518864292118608) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 8117459193125526880288) (lf 1843297) (lf 1843297)) (lf 70926889590881)) (node (node (lf 122608365609119) (lf 9298023803242437673012) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021045) (lf 9445723832432693313544) (lf 139100906021045) (lf 139100906021045)) (node (lf 15503777959) (lf 1062963868517138480) (lf 15503777959) (lf 15503777959)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 1116994971833925690) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 9150666047623862812768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747592) (lf 8707908114877520871436) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16175145169)) (node (node (lf 88520417992841) (lf 8412471988117571960860) (lf 88520417992841) (lf 88520417992841)) (node (lf 1360121175480778766) (lf 87964353167392) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8120967255) (lf 7674584209669826576410) (lf 8120967255) (lf 8120967255)) (lf 139654890217658)) (node (node (lf 1286173) (lf 963886879764824104) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 8559919828922833928200) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 9445777888822361391136) (lf 70925010313249) (lf 70925010313249)) (lf 141304224686305)) (node (node (lf 35736342749209) (lf 1026930679088971840) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808193998979228) (lf 8707502790911056789516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608659657) (lf 9445624781828193304636) (lf 128108608659657) (lf 128108608659657)) (lf 1080947483117223960))) (node (node (node (lf 110511187370119) (lf 139651399680126) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 98415417884680) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465167) (lf 7305649321597894688782) (lf 5436465167) (lf 5436465167)) (lf 2056403)) (node (node (lf 10403111059) (lf 900822190524940316) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 120952453488688) (lf 62126769446957) (lf 62126769446957)) (node (lf 68176164135002) (lf 8707755000186771390490) (lf 68176164135002) (lf 68176164135002)) (lf 141304224653501)) (node (node (lf 51131384602653) (lf 9297996777246626889772) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 7305631303900850290696) (lf 16845873339) (lf 16845873339)) (node (lf 6913040483) (lf 8117459195324550135844) (lf 6913040483) (lf 6913040483)) (lf 3522863)) (node (node (lf 123708011454623) (lf 9298276011418640646208) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 7674566187574735667212) (lf 12819325087) (lf 12819325087)) (node (lf 8855486620552901755048) (lf 8191291226307494019142) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 756691608480841758))) (node (node (node (lf 106507) (lf 1135039057157390448) (lf 106507) (lf 106507)) (node (lf 1044936279962468488) (lf 806234502648332300) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101206673) (lf 8117414147233648443406) (lf 15101206673) (lf 15101206673)) (lf 16712114357)) (node (node (lf 10671546503) (lf 9150593952646429409308) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 1044938479656304700) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332690001951) (lf 8560027928508030550048) (lf 53332690001951) (lf 53332690001951)) (lf 17114816735)) (node (node (lf 8117414157133615939724) (lf 8486529189186280128556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977645) (lf 1062924286098276360) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307766132901) (lf 891816085010481200) (lf 130307766132901) (lf 130307766132901)) (lf 3457381)) (node (node (lf 8265006124671490523280) (lf 1117015866312949856) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228420168508112928) (lf 891789696731316236) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16980517101) (lf 8707854109065387671632) (lf 16980517101) (lf 16980517101)) (lf 864783497096069160)))) (node (node (node (node (lf 89070240841860) (lf 837768496401563700) (lf 89070240841860) (lf 89070240841860)) (node (lf 125905424130211) (lf 1026943874570682464) (lf 125905424130211) (lf 125905424130211)) (node (lf 126458200129735) (lf 8117504218126684389388) (lf 126458200129735) (lf 126458200129735)) (lf 62129722695729)) (node (node (lf 351306061715726346) (lf 963886878691082264) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 12684992677) (lf 1112503466699915278) (lf 12684992677) (lf 12684992677)) (node (lf 5839151175) (lf 8707908115977032499214) (lf 5839151175) (lf 5839151175)) (lf 1153058410315284712)) (node (node (lf 3320675158540660465674) (lf 7084387486198430908456) (lf 3320675158540660465674) (lf 3320675158540660465674)) (node (lf 2023575) (lf 1062977067421630568) (lf 2023575) (lf 2023575)) (node (lf 53332690051105) (lf 9445624766435030515744) (lf 53332690051105) (lf 53332690051105)) (lf 70926889394241)) (node (node (lf 122606218076303) (lf 1080980470881976372) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472885) (lf 8707908112678497615880) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731273498665) (lf 1062970465587003440) (lf 57731273498665) (lf 57731273498665)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1026926277821235264) (lf 13355835527) (lf 13355835527)) (node (lf 6912548903) (lf 9372063005305799114848) (lf 6912548903) (lf 6912548903)) (node (lf 647179) (lf 693632411162066958) (lf 647179) (lf 647179)) (lf 1153054011597586640)) (node (node (lf 114908697043081) (lf 900814493943431196) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564847) (lf 1112492472791433248) (lf 1564847) (lf 1564847)) (node (lf 8053850198) (lf 891797393312710682) (lf 8053850198) (lf 8053850198)) (lf 70926889361469)) (node (node (lf 51129505521691) (lf 1135023665605214248) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 639585917098639368) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 990882084149395492) (lf 70925010214945) (lf 70925010214945)) (lf 141303419248833)) (node (node (lf 432380750814494748) (lf 1144024269400817728) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 4362592287) (lf 6936669403027247153164) (lf 4362592287) (lf 4362592287)) (node (lf 132506789404841) (lf 8707800054874742849596) (lf 132506789404841) (lf 132506789404841)) (lf 774704907478728732))) (node (node (node (lf 92919001325701) (lf 136353670103160) (lf 92919001325701) (lf 92919001325701)) (node (lf 89464347826474012186542088) (lf 936847137911209992) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1712209) (lf 8707601871202370748430) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 3557007385) (lf 9298023790048298139676) (lf 3557007385) (lf 3557007385)) (node (lf 504438345926279208) (lf 122057803939888) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 68176164134940) (lf 8707800036183045177370) (lf 68176164134940) (lf 68176164134940)) (lf 9445872513900345131196)) (node (node (lf 51131384569869) (lf 9298023798844391161900) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8707583853505326350344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 8191291207615796346916) (lf 15504007331) (lf 15504007331)) (lf 3522869)) (node (node (lf 106113677893777) (lf 123159531028576) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325151) (lf 8707583855704349605900) (lf 17114325151) (lf 17114325151)) (node (lf 8255283307) (lf 8191345269503022563398) (lf 8255283307) (lf 8255283307)) (lf 116558836924446))) (node (node (node (lf 1879154698) (lf 1144052853481914492) (lf 1879154698) (lf 1879154698)) (node (lf 102266259734690) (lf 1112497969007476748) (lf 102266259734690) (lf 102266259734690)) (node (lf 132505178546321) (lf 7674737325460087685134) (lf 132505178546321) (lf 132505178546321)) (lf 16443547829)) (node (node (lf 1253401) (lf 9298239962830412316700) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 990900781685899334) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 3542202753600629358622) (lf 936836688792387616) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 2105473)) (node (node (lf 18144022454287) (lf 9298239971626505338924) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311917) (lf 8707709954294892953608) (lf 68723839311917) (lf 68723839311917)) (node (lf 9003074085041039229092) (lf 1044938474622779440) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457383)) (node (node (lf 11208532131) (lf 1080989268317175908) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728441) (lf 1044912086343614476) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127590573) (lf 9445732879214366670928) (lf 139104127590573) (lf 139104127590573)) (lf 1035920282936459304)))) (node (node (node (node (lf 1105927) (lf 1116991673299042356) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 1080989269122482276) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035271) (lf 9445669791436188024844) (lf 128107132035271) (lf 128107132035271)) (lf 70926084153425)) (node (node (lf 96217938927759) (lf 1117009266021957656) (lf 96217938927759) (lf 96217938927759)) (node (lf 15906349229) (lf 1062947927880466446) (lf 15906349229) (lf 15906349229)) (node (lf 122609976631447) (lf 6936696432321592819738) (lf 122609976631447) (lf 122609976631447)) (lf 1153058410315186360)) (node (node (lf 102815008792731) (lf 9371810772940340330536) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 5903588682303826657288) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 8707800039481580060704) (lf 70925010329681) (lf 70925010329681)) (lf 70926084087873)) (node (node (lf 7010483411371519295630) (lf 9150449853951027707962) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103915996946589) (lf 6051171644292049518604) (lf 103915996946589) (lf 103915996946589)) (node (lf 66528037642341) (lf 1153043558988234800) (lf 66528037642341) (lf 66528037642341)) (lf 702645114417414168))) (node (node (node (lf 21991843241990) (lf 1144019868133081152) (lf 21991843241990) (lf 21991843241990)) (node (lf 11745435815) (lf 9372063014101892137072) (lf 11745435815) (lf 11745435815)) (node (lf 1941713) (lf 9445426598155821203470) (lf 1941713) (lf 1941713)) (lf 2023669)) (node (node (lf 936828446616682632) (lf 8855211860285916020764) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941189365801) (lf 936847139790258212) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376104027) (lf 1044919782925008922) (lf 6376104027) (lf 6376104027)) (lf 114852675792889672658288700)) (node (node (lf 33537051025421) (lf 8855464068462118993960) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 5903651732698609958920) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025113761) (lf 1153011673150652452) (lf 123710025113761) (lf 123710025113761)) (lf 9482770506746634698944)) (node (node (lf 88521357631633) (lf 8855446067257749012544) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228243487) (lf 8191048000041778364428) (lf 4228243487) (lf 4228243487)) (node (lf 132506789388489) (lf 8707854098070271393852) (lf 132506789388489) (lf 132506789388489)) (lf 109961632940060))) (node (node (node (lf 110512261177481) (lf 1026943870007279712) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 1112516660436992008) (lf 128104447402121) (lf 128104447402121)) (node (lf 7516856398) (lf 936826793187737614) (lf 7516856398) (lf 7516856398)) (lf 8121131109)) (node (node (lf 3489890328) (lf 1144024266984898588) (lf 3489890328) (lf 3489890328)) (node (lf 1482931) (lf 140749501890608) (lf 1482931) (lf 1482931)) (node (lf 139103322218653) (lf 8707854079378573721626) (lf 139103322218653) (lf 139103322218653)) (lf 9445872510601273245884)) (node (node (lf 103914386186381) (lf 1026930677746794540) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 8191093033839028895752) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 8191345250811324891172) (lf 7315726437) (lf 7315726437)) (lf 3522875)) (node (node (lf 123705863905425) (lf 138552693817468) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862567473) (lf 7305649320498383061004) (lf 70922862567473) (lf 70922862567473)) (node (lf 68726792429613) (lf 8560289158177139441734) (lf 68726792429613) (lf 68726792429613)) (lf 1080950781652107294))) (node (node (node (lf 95117487743109) (lf 8855139800492854706200) (lf 95117487743109) (lf 95117487743109)) (node (lf 12483674274) (lf 1112510063635562508) (lf 12483674274) (lf 12483674274)) (node (lf 14430150867) (lf 9445624756539425865742) (lf 14430150867) (lf 14430150867)) (lf 1040503)) (node (node (lf 2214797321) (lf 8855211861385427648542) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 1062958375723958342) (lf 1564857) (lf 1564857)) (node (lf 123710025162911) (lf 1062937480237809696) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841345)) (node (node (lf 88521357615255) (lf 9372080991117006307372) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810909) (lf 8707754990291166740488) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611172) (lf 990900775847247920) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3473779)) (node (node (lf 1859747) (lf 1080990367828803686) (lf 1859747) (lf 1859747)) (node (lf 1153027620231151800) (lf 7674692288364302270476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114734823) (lf 8560289170271767347292) (lf 17114734823) (lf 17114734823)) (lf 810742500590780460))))))
set_option maxRecDepth 524288 in
private def p28639 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c0c78e8d031e062df478c84411e56060409d8cca9e5704bc0558445014237340088143024e332a78ccb7d1e063c6468184351e5605d40c085e51cfa333a795cf031e12340a781cf031b5a2ff4786c28d1c793c0e6818f0d1e560604781815117713c0e7878435027e3c0a798c253164d3cbe15583d905a93cb671e8c0a9e57340c5be8f0f1e3e3ca60598f069e4f02cc792c18d1e0d3c8e0058ea89e43004c13f4f1f886a17946e94d039a062df478d8f1d8882369278dcd0316fa3c6421a85e51e293be600e81f91df13c661458f158882374a681cf151e2e340c0a28bfc9e2f05440a38bcc9e2b10d47868dad17fa0a342f24f11805602c40514f0d9e1a3c3e145828918253c0e2f28c129dcb10dc03d4b7d886a113c6a08b7d1dc93b7621b813f00f53b6e21b8ee296fb2df42268edb031a3b7277dc2b904fe004c0514edb889e350476d8f031b5939f621b84331cf93b6e2268edd16fa05d42278d41086a065c7888efb1db63c5409a8f0e9e2b10d42f283dd1bd214dc0db4f11889e35045be81971db63c4421a85e516fe3c4e01580a91d513c462278d411e1a052c09a8bb89e1f17946674f0d886e10d42f28f0b80f6304a764c27f1d9209ea77dc44f1a821ba421a85e51db60f7416a82d70556094c6f28eed8c5a18325bec44f1a8210d45be8ee58bca31f25bec44f1a823bb42268ee51dde3bec5be8b811e0b15047604efb9dca113c6a0844d1df63c1471e8f09181d3bee2278d411dda10d477d4f05889e35047824f0981563c1e15c80a49e0b1ba478182b9014e183400f862d0086094c6f24f03886a1792780ce3d181d3bfe71e8c149dcb11347728edc9dfb14cc2324ee59db6113c6a084351dfa17946ed852d1dca376a77ec44f1a823bb421a8d531df717946f44ef9853208a277bc0a5014e00ac0624d538dd214e42844d419a8231f41458c6a9a830a046a98dad050e3bd46a04d5385020a0c1458d531deb0ae44984ef38a6e1192778c02b01520282777c02b015e0282776c4350bca3bac2228ddb0a563b92775ce3d18253ba61a0827e9dcf14c42324ee59b5a055421984d29dc7052c03d4ee18a1e119276fc6e91b5d3b7621a8de11db236a276dc4351a2a340c76cc28b0bc93b5e31284649dab1a2c343850c9da71a2c34385049da307e400b4ecf8be617bc1d74ecd831a3ab2765c34d02513b260fc82a89d8f3b1c623819719493b1e0c6818518753b1615c8ec383f209fa760c6e90a113afe44a84b514193af63168ebb8b12181a75cc2971d6f07e41164eb58d760a542f24eb387e60fec18c4eb185ca0b8c00b4eaf8a4a3082756c2b9014d3aae3a186030e793aa615c80a29d4f1ba439c4ea58dd21412751c45d1d4310cc2684e9f9d3e3a8428c85251c053a8674f8df10a2237da74fc51b0a62149c6f54e9d9c46106a74dc06f028a01da74cc18703160c62709c2371c253a5e29684649d2b0ce408646ad81da129a1e8c68707a21ab237ac6870de93a4e19d826e9d230b7c19782f49d1f2f240a08cf89d1b0c0c17f81a89c6f1a1471b4e8b87961cac2014345829a32ea16dc2db02260d12744c2db06891e5e18182ff033d1e563cb87949d0f1a1419d86989d0b131c0be81149d070c3c2014e8183b6100273fc1d7080139f606581149cf711fc25447678ece1da43c947538f0e1d4a3aec7970eb939de2db8e769cf30cb41374e77848216421f2c76307c9396e342833b1cb539d634285c30d3139ce3428e5a9ce30f543054e6f86661d661e583fe8e93095417d87590e911d5e0aa8bbc8e8b1d143ab4e6d85be0e5c195867305e91d2e3bd874a9cd717c436d4e6985be0cac17a41a58ea21e120d0c1a1061e0692733c13d1765399633986d89cc71d143b34e6199ba308c0998d248eef1dec3bb4e5f8d0a19bc19886989cbb15542c847518f221d42356c6ad0de9396e33486989cb319dc17b4e4785c21a1c356865885e70b7c17942f785be0bda51fc6a306870b6c1a147718ee21e5c3a4493183f209e248bc339122703a408546df88fe1232178c2df05e11b6e36f86410db522a6454891306ca245a48fc68b01d211fc253491d8d0a19ac723457f8d0a28fa2bcc6710db910163428930821f15e4321857e820f043c18181068803101417f84009237247c48d8703123928fe19d866d0d3928ce4e28a330e3628da51ec9c9147a1bfc51f4e578cea15d272ac33904dd394e2af85a89ca30ccc1378e4f861a0ffa34fc3370d3d3936342833b0d3d28ee2af861314751246199833903d9122624486450921392e320864f090d392617280eb1c4509c6374860c84db09b418082709c8f0cec34e489f9c8e227a49ac33d0d3d24c619e869c925f24d449884af125d391e44c8897895e225a34bc66b0d2d39161428e3c9c87185c720c55f0bc538fe12880429c7b01bc03c4e3b849a38e601180429c6f19a434d4e3580e20252719c24f1c63158c1064e2f866a100a3acc7970eb138b60098e2b8b12106a714c0250129389e13280669c4b040418c4e238d12090418c4e2187a21ab41ab4223842e088c00b4e1f867203a4254810b0062018420d4e1d866a074c08443ed876e06c41f64e1b866a0774086489b896a12bc44d4a13863a0b64105836f05d5226e44d8a131c3303a42534e178072107270ac31d06b60f9a709c54f0b05084e109821d002d) (q (ReplayFast.packedGroup 6 0xae46364ed9811e112c0db8d0517fe0514047844b036e2ffc6db828d1dc93b1676282a88efb1df431e41b7811e114422584351dc206dc6f58df5160f1aec76c41b79dc63b840478453089606dc6f78c871a3e053c1ee8f5f160e0e0c1a082b904f609fc009808701452c1e047844b036e114c6438ee11dc62c1c0cb8cd702ea347c6f7814f0d6e37f43748eed161e3cd2776c4370866045a583c44b08a6321c7af8def0896114c6438f571a3e0f740a783830896347c1ee86b71bfa112c3748453190e3bc45c482b905ae094c7768df8836f3b8c770808f08a6112c21a828b1eba3d9c0db844b032e2c1c09a814f19a12c1e0db819702ea0a2c22584350bca10dc21986b50d7637c466886e9022e2c1c79ac34105723cd20dbc28b08a6112c21a8147036e3d9e7ac8c809e6b183c306827f0c5a07fc0fe8590836f0a2c21a85e508963bc41ee86bb036e2e0c2878f349ecb004409641b79de2112c35d8b830d6a37c435881b69e9b004c11641b7889606dc3168f4d1bd93d8e00982289ebb0a2c770808f089610d47ac8d189eaf0d04688c2b91a213b8e047844b1dc23b8c7ae808f08963b84771843505163d5c7acc6bb0bc93d5e76d8c169dc710d468f8d191d6a2f3a770c08f1dc21114771853908963d5c7ae844b1dc614e47ac8f569ec304d45dd4f5b85723bda770c08f1dc23d6a7afc28105063bd46ad4f5b888a3d6a771c451089630646fa828d1dc53d6e2258f571eb63d7676d8c1c9eb7112c7acc43505163c7c76d8c1e9eaf10d468f8d2105163c7e35a85e49dc3023c2258ee11a3e3b6c2228c1c9db70a2476d4ee1886a0a2c77085e49dc711442258ee29dc31114770808e9dc7306476d8d1a9dc30a2c229844b086e3b845d38ee318893b86358828b08a2112c7708f0f9c7a3062770c28b089610d476f81b70c5a390460d4edf851638f20dbc6e91ead023e0db8dad1e3e023a73ec52909a135060ba8e7c811f06dc6d28ee1036e36942268da91b5a023c7878da70d663b7c6d7844f18d635043588f3b089e31ac7ab862d1b5610d47204f578e7e1ce419b83fd1eab0af43064f2f8e7e3cbc3064f0f888a3c3a7a2c49309713c3e0db8da517fa113c6a08e3c9e030cd41fe830f021506de0db8441011e3d147808f0f1c793d4e18783fc9ea300847a7c0ff00813d3607e825300893d1e01089089e8b10f40db4f2d81f60362785c0f10951220e44183671111333607e804496fb07e41174b01805602c40504af7886e01da0dbc08f16fa06dc2228f16836f2df4047844f089a3d147858ccd036e3cb435880ab031a0294050803500662bdc35d8b0115fe3d1c6f44af7831a2bdc57c8ddd1e8f3acc15e85410dd21cf40f68d0f867a0c62666cdd70d7637820dbc08f089e3d147858f4702ea065c6668d151bb614b40a781b6999b1aec6878ccd026a14cc0db4f49805602a40514f47811e113c7a28f0b1e5a35045be8ef11e8e34546f48b7f07ba1ba47a48de50c5a3d2e15c860c9e93094c16b4f478d7637743748ee10a113d162228b7c9cf71a2c73d4f438572183a5bec08f1e1e2df471e8f009e7706347824f2d8d6a1adc6ed4f179ba61aec6e64f0b98fa1aec63c4f0198261aec60641b787ba06da688c27f0026029a5becf0f16fa34447964eeb9d660c6434a87429a233c3c2268f0096fb2df47878f2d089e3bac6888f2518f934462278f0f1a223cea775cf0f1dd6113c29d8ed3011e1ac435a8d1118fe3c1437481bf0312141473d84e89a23023c35a8f0f031a38f47828c1496fb3c3c5be844f1a252df67878b7d1a21344e6058edb1a192df66898f0f086e3c5c7a38f171e1e10dc785808f0d6a3c3c7a187c71e8a2df46214f4587ba1ef420087370a661f0a7a1cf0f086e3d0c03d8ba49e873d0c7834b7d85722df2689cf0f1a2634466888c0b1a1a052c7a44d119e1e11346888c0f02963d12689cf171e1e10dc78580c11e2e0314015808f0d6a3ab404f8f0f1a253d2621b8f451e8f01ec6054f45886e113403d8c0e9e87065c0b44d139a2610dc03d8c149a2710d421b86e90c1a3904316807b18212df621a8d171c821ba47768d12811f2df40478dad1b4a3c7e786844117f9340e21984d4811f2df4681808e9e2b149c2674d0385163c54787408f9a0611040474f1b89122162681cb7d1e3d24261298042905b0d0413d408f9e362df478f808f121220b421e8d030db621bc406883d08d20aa40fc8eff07fe3d061e282b704fd3cf637985089dff006c081826100d9340e2a28631107221bc23d8727084a183430382b30d121644321864d0db920b678d8b7d1a063c7c04789091e7611541ef843d086a3bfc2a28631101621bc23d8425105a3cfc6078de11d6a375a416c2b304ea20b41ad881d0ce61b74324864d0dce16443034eff886a30546f48eb51bb924260478b7d1a063c7c79d84551e02242416a82ab1e7e10f436d886f08d22132484cb7d1a063c6c77f8f1e811f2df46818f1b1e3e3cec22a8f011e7a0b54155808f1e7e10f423886db1396072c4844f3d9e362df46818f1f01763bfe79d8f3d08aa3c0429f843707be3bfc760817501220aac79f4f3d80423cf279fc63104e13cf671e8b269e7738f45d24f39853224c279bc3dd05a93cd607f81ba9e6707e41144f2b82b2049a78ec33507f93c6628a84d29e070ccc1ff4d0396fa) (ReplayFast.packedGroup 6 0x327c1ee84010eb61b6c41e48c1811e2bdc4a0807b118237a63088f4a9183112c76c8de90eb722bc64f83dd08021bbc783819706ae1114785426784ce0c6217dc2fb02963d8217dcbcf027e328a0b7c2fb0ed21d6a03dc08f00f605bc0558af70db625042258de91ed23b644578ee311823b141a08382918323040eb89569dc7112c21b83df1dd905be03d808f0c222bdc4a0844b193e0f744578de91db2053c20086db12ae05bc04188d69db31adc35d8dfc9bd337bc30d8df082df10047ad819702de22d47628ec11e952bde0478611136b1ba47a5413585323bd203dc08f086e04d405589b51282112c4578af7183a3d7c03d4af7811e250422588af086e186c60f8f3500f526d679d8135888a023c4da844b026a327c57b814b183a186c60f4c9f9a3e186c6904af7936a112c45784371dc604d44da844b115e023c30d843708963bb209ac08f0c2204d24dac08f0c2204d44a0c9411ba618946f449418c3618746ea41358dd2354c04f860c811f06dc220808f08a604d44a08c731e1a2e8a4a0c135036e023c22889411b8611042548e3d180525064da812f026a06dc4a08c9f088204bc76c843d15ed3b660cb8f6e993f06dc4da812f128204d40568ed91efa2bde57b8bcb176e04dc6004af795ee04cc0a68cc695ef341c0a08c9e89530a3425449b5826a06dc04789b50882114457b8c029dcb0f8c359883c936b06dc22089b49dbf008c7a749b5836e3c9c76c8135036e2bdc5e58c01180e3d9c20086db18120f8c359852f136a270a254c281050e3bd45ee4135836e023c2298451095204d4649828b08a2114c21e8f79191504d60db8441026a12a40db808f08a610f40aa815117513b061708e20826b06dc22084a9011e114c7b88135011e12a42298ede826b06dc09a853f0dd218c421e8f050a0a3b040c48e7b0382238a76fc28b086a3b9478f8bb0895304d40db808f08a212a4097894108823ca40c08edf185604fc6714edf83023b7c09d8bbe9edf049c7acc0110141250e4a18c2102862efa4a1c13f02ae336a4a0c0b30a7e063458081e703d60cd429f89130a0d12a60db808f1282250c22084a89287110421e828b08a210d476f8f59184125060db8f27026924f64a0893d0e06250a15ac2b5063104d676c8135036e023c2288f6f1efe052c0a78f81888230827bfcd2302ae11045e94f6f836e110404781350952023c09a8ed91edd3d563758f549edf0a2c2288f6f1ef230827b7c28b1dc935061e48d41034d3c2e762880086af0b841e78356895311447b78c2a826b06dc0478453095210f409a814702aa311a09ac12f1efa1104785814b026a053c5de4f7d832e049c7bdc0111d593c2e785815702862eca785cbd1027e3292760c6310dd23b0434287409d8318c43748ec10e7e1d0433486dd0c9e3c2c2824f79886a3d627bbc6bb107912a60db844109513db632685910c1d3b6e41f88350e0620ea254c08f08a612a47b88ed909523ddc1ee8edb036e3db40ce819702de3d9c20088b511aa3b1431782b905c238841ab860f0c9219342c8803508e2028a7bbcbd71eeb0a2471e4f7385c20d5a7b8cbaf1edf0a247724edb85020a0c1448ef517d13ad615c8278895306dc0478453086a0a2c75a8ed91ede3b6c2548f710bc9350618183fc895306dc31886e90a7a023c75a8ed91ede0a2c21a8ed30a0a3cfc07883d309520ff419b8d410e7112a639f87410cd21b7432784a89db70f740cb816f1ece100436d88d70d6a1aec76d8c269edf0f742298f6f1ee614f420086db1ee226d27b9c5090dd2100436d8f71139611c441e4f718d6a1aec6484f6f87ba3db67b3840105720294235847113613b7634584a89d6b06dc04784531db23b7421a8b9d1d6a311a76ecedd1ecf0ae479f4edd851610d42f286b50d7634a276cc43d036d26d64e58473136906de047844b1db206dc2298c6d08a236cc0c68db71e1a3c245ff4ed9836e023c229845108963b646418c871dba061461c813b0896114c14584351ece112c229844505163b945d34edd811e114c2258ed9190e0a2c2288c83086a3b745d384451ecd3dae14c8f5d83f209f276ec28b086a3b7475a8c809dbb10d46a98f1f19113b660db8ed9011e114422584351dba06346fa8445115e3d646f54edd836e3c2476c47878d2a1d023bac7870ee93b660db808f08a2112c76c818d0302334c4578edd18313b66047845108963b647ae8f6982a2055460b4f5d9eba054460c4f5d9ebe354c7ae8f349ebf054460e4f5d915e10d478f4f5782762eea79ac151183d3b66047844b115e10dc771808f1e6a112c45784350bca112c4578ed89e6b112c45784511e1e112c45784371aa63b8c22588af086a179422588af086e1ad4776c07b183d3b6622584371db21aec771c07b18393b66225843700f6305a457c28b1ebd06de0478453089606dc6368db7115e0a041438ef51a8522be04781b7115e112c2298c6d1a0a11446d98ee3032e3b62771c44b025e114c63682b9014e00440938ed9826233126a0c6b10bc922be0478451089606dc6d9845318da22bc0cb8d41198922be76c808f089606dc6db84451b6210d445785e49dc3094c71c48af88961acc6dc844b08a236cc374845318da3bc45b98ae91dc202940538013006a09e4306860f0532020c3168d4304da36d472e824d0ac222ba770c44b08a6))) (q (q (ReplayFast.packedGroup 6 0x16247c281ff1b71020626580890f022ffc08c80ab18da11546d984531b4a02d45b980211ae23df46d884351b6e0a0414380811a8607e449882ab056e0acc57285e101221acc0ba8f9095cb2b94574855b0abe08b46da82630b120c642518e16899702243c08bff023202ac63684551b66114c6d28d711e2e36da08cc0890232132a79ac6e91d79046604484551b66114c6d2878117fe046421a8db71ae23c5c79a8f3b1ece350a79ac281050e3cd27cac26500c504660448119099731b4265818d1b660ae422880a3006e3692265c4cb0111046604484551b66114c6d2878117fe3df421a8db7023235c478b85e30ace350c14c848910090466044878117fe056466280cb025e10cc6db8d71050e350c08c8f6a961300c403244cb8f1e01e46b841ff8c5a3972044c78117fe36dc04481ff18da060405584cb1a060ae46b88f4901462dcc0058013006e022c13f829906ae3b046a186410c9a19247a5860f0ace09342be8b090b6a24927afc0cb027a04520ffc08902ea1e045ff8f5f016a07fa7c1c31901df03ac07780169ebf02246db81750f022ffc265858716e600640458281053235c46a185671ebe001400f8025041a38cc6d2824b1b6a108c0334f5f81123c3e0ba8092899702247c184cb02ea1e047878bfe9e6b3cd40454f0f825e05647b68cc48997131425f8cc5030a36ca101c4451b6107fe2c38b7281131e045ff80891e1231b2044c78117fe02246b88db71f0607fc09e8cc5024e034c2658f5f04060a0414c84391a86159c4ba8db91e0a36cc7878f938a22133a787c4c90bb63c3c24488529e1f043c31688551d8b19d424749758d66186c2f444cb9f0607fc09e8cc50112049c00a878117fe021c13c82ab1c3e02d45b9420383fe01c46db8f830f022ffc1018f5f0532350c2b3843b0996179a0ffcf831b6e07fc21c84d109aa1acc6dc8f051e1d07fe7c1808900e210ec2648db71d8a36e436d86b309122392044cf8309921e045ff8db7025e05640448cc5098a032c7c985dd1cee1b8c1a08db304fa3dac78281ff1a8636e436d85670d6625d44b386750af917762ee84d49f273e0c3c08bff02b23314262807108753e467828db89f1f1acc6dc4f8d8b12105a7c5c24d007f008407e803e9f1314442684f878062005a7c2c6b30c36179208cc34102313e0e7be8db09eff09340214f7d8f0211145ff4f7980423dc60be80929edb032c08a4f3b803a3cea7b3c5670bc53d8619280629e770a64045420380e21e045ff828104062dcc00c8f3b0115080e3c08bff05023d7c038802104053d7e097808b001a049c09e8cc484071e045ff82811e76022c006801d024e350c66280cb01ba080c0044f3b8f022ffc0ac8cc5098a10ea79ac01d1a853ca66d88f1f82a601da78bc6110c36185c6dc8e6f1b6915ae0fd856a9e1f14446d94f0b8c1e142c2c08493081d3c1e2c0840c9df707dc00b4eed8ebe1e72771c58d0ab13b66374873e9da316042074ec5897e3c146d94e8582a601ba73bc4c51ceb032c08c4e6f8b12397637486068b0f0084049456b8ad6161c2ac4e298b12182a710c0210081387e0108e349c3300dc7544e158926102a709c037014d162e02e84188493162c12447818f0238f26f4c025112f12642054791804a102a3c7c037014108ce01882328e8f00dc75641f583ea1d1a3c0cdb7051a35c2324c6491ed91dee29284648ed311fc70f46e58896117a254c28b09511b8e0398e848d271a047094683896a225a2c2c6810b09160e340858289371a0c24d467d8cfa1a4a33fc67f0dc90bae33f86e2823701cc08d411980e6046208bc073022d04560398114812f01c404b42d985b20baa048c071012102660388098812701c4049407d87663852037c06f00f91d7e3b4875e8e9f1da43a7474d8ed21d320fac77b03e91dbe3bd876e8efb1e443be477f8f221e3a3b6c7910ed918f63c0863c8e8f1dfc31e41f58e8e07d2689c45300e238a2584c6891ced1ab624186ac95ef0cec73a4a138d1239724dac72b1cdd24d634289348d2f1a1434b469f8d0a1a7a34ec6850d391a66342869881ab0b9406a469b8d0a1a6a17ac2df05e9164634485909283199c509491d8d163862252c68b094912b634584ac894f1a2c25344ab8d1612aa460c29b1261170e2e1891c877f1a442d5423380363b42070c1811ddd025601280710082010c0498095081603841df8235046522be1498e3c8eb71aac13e474981ee05d40f34325805a0c9203bc06f00ed0c9601783188467010c02083250e91023e0ae812680db03f4020406b80d6002c036407b8d76134a03cc07900f636dc04786111b4a186c6dc8451136a36ca03dc08f089618746d64079811e01ec3ad8611118201e4119845115e622bc0c08940915f01e478342339e0e06043088b0880f32304047807b0eb622bc1198451015601e4605443784c60c62119c8c1011e01ec3ad88af01562bda03cc43700f108ae119800f0455340e01a82bb01452bde21b807918312306047807b0eb6230457b8d1308a2346c6f5814f1a052c26584894192823bea689c75b15ee10cc6e78d0d1b9a145c0a784d2993f064418c4af79e2e11446f586bb1be925067108f4a918301ec047875b1182111422888af1e1d23063ad88af088a344a3adc44b089a18746f0407b80f63c940478af7128201ec4608de90896) (ReplayFast.packedGroup 6 0x34ea847c0211c7d42360fc834d04f9422e011840ca11315bc2fe5087893a034c24250858156420e0c6878ea1031b3c2fe507f802a033c44881a69f9700e47e5507d80b63a5283dc0e50a0d41e630f846488c714c4231507796fa0aa22c3c44f0b0d41d60998076a0e700dc20c4fcf80163f3a838c44f20d941be225906d8a66117262acfcf00c5280607d87a8929b114c3c849458932275226dc4db0ce21b52495c92b18aa157c62b492b8ac6159c64b48b58c3a18646bd48b3894e227a1b4c37506f60da44c248b19166249c458835b1169249e459835f06ca251a2ccca011256166449348b3916625141b8894ca0bb0ba455d49e3a0ba278a4a7d06d12ae252c1ad894ea0db41b44a68367128d41b61b0837312891de6760860c8e9f007c07b8040855f0abc3a7877881c7039c07180168113022413e506b853a0202834c15100dd419e2278e349c3f113c70f4a4994c240dc524506585660adc18c506382ca1b442745061849e24fa82fc575053615ea82ec28d13c9416e1548802a0b3185c2af8a1ea0af0a340375051a0a22e9a82ac61508bd1b8e06586e2a0a70ba41278210a0a330647dd8bbaa09f188c22f504d80420094593504b81da005a6a4c1f9003608ba698c67905ed2f9e14a82931a6127964f28d79051e34f24f2c289050a35224f1cbdd180e0a0c5f4489397ce159c617489187a60f3c13f488f911e278c44884af1125278e25984b113dd223e4f1888f096a2792824c02508a60262823c44d08bd2f76146828705162f727f7c6611fdd41163a287928f1b1d743c64a018b4a166c5005043889e3172820c6890d0e181a81fc00f04f940f671e8baca07700e420d50378c3a3fea50ac13b0101227e44f8683142328542588a1a8d071a0c2598a109adb2a7c6898afe9acf0c9403449f99ace27e44fb85a3140927e62d085a513f1359e494892b0b3e24926b0c6230dc93566006800b01e935460ad901c9a7705d42834cef99de35642208be7087a3c7c6b04cef99de34ec6b64cefa06e33bc227844d089631546b38d510e8f06343a350378a6640dc22e50398d76135a81bd0371a76358281bc4330292134281ac14915d140ce26281371cf935b680a8d609a77110c6b6844517ce38f41468d3aa0630a5471e502f804a1032816c44d203d40ae0c28506a05339dc06e836709a9409e35d84d49ebf13147af5025854209f2811c181014140860c08b00a03f146422e501d869a406e0959019802a09f280bc02308154056292845ca027050403b5011869a04aa1e0c3c105d5403e00580130461062e15e818b014940362118fc6a01715842f15009878a3dca803c0370145401635082eaa0071bfc1dc83e8876f0edc1f4500187463a424fac9f51256249c2ca892493eb40042d1859d13e94006500859713f139067208fff886a117a7fec61d0dc93fee227845e9ff31aa437a4ff78016106a78cc4bf1e313fd629c8ea49fe7124c7524ff182823e3e26284d09b6f04e403b4db5881612c406c4db3831a02826d2c6e902ea1422682c52d08b92ffe2258d6e819b06342844081810234145ff8da5019936c600880689b4b11140a48db08abb19dc2ae4cc5849a31b6106800500852dce155860a8337066c0504ae7802609e2571c02508a6024a2aec22505e5154e77883d31e91080e2498418819b2dcc1018da500622ffc0408d0515c62b9c2228db115d203ec2948f2d01be134426b84b9000e0334064843909861994249849b083a10643b5858108461df46da855d0aa5080e5ff8b73010234146628db718da3f946d98ae9040536de5ff802508a636da787c2a104f136de22284471b6236dc20584931e1e02046828ae91b66141c286850f0dd23e3c26b4fef863e19f2662c0811a0a33147f6c0cb1e592dce0408d0516e63fae07c8fe981b2000c0204115819604527f3c1a7079e04aa7f2c1971de13f8e3bf86bc9f9300847e44fe1893213da7efc0f10955099e12f82669fbb0af405383d70c1d3e460a68076856b07e47c842b185620ad27edc19b033a0c627ecc4831db92ba628b8ae89faf1ba40ba850c9fab127c2424fd38432005a08ac179098e045201ac033006a0c6264fc195193d3f3e009822e8b5b18342d6860e97ff02046828bff028a3f3a7e8c4a109093f3e03b8bfe9f9b006c06080649f9700ec18c4fc988aa05ec0494fc7806238aa3d3c1070f4d3f161288e389f870cbc0864f298a2a133a040c081088e3ca22e7c5890b9d3f0605587f09f7f032c09c80d89f3b19bc7ce4f9580363e527dec66f05e93eee22a817d012d3ee635583569f6f06347774fb5815e340c74c8eee9f6702bc7d8c02b1d513ebe2638f7c9e532ffc794844301013eb606581390dc53eae00a80c704520b9c06d4fa9881a0aac7d3c5810c153e96011806c9f470ae413f4fa188aa387a7cfc6271c513dc622a8f709f3b0cc434d4f9b802a08b27ccc02100d93e5e19882f4812302446894f91853608b27c4c2811c791dce15c88c08edb1dcc3b685689efb04e47b64f678d92196278bc0a3037e029a712c7210db1385e0508033063135c623f84a69a870cb417a4ae9897e1342572c1031c491e0625180f4899712fc7c441198a4e1a4450d409185562302044c3cd1ee502066db878117fe022421a8f7d1b6204640558d7118da114c22a8da51b66132c0408e411b6a)) (q (ReplayFast.packedGroup 6 0x45ae0678016a2d30b7c171822ea2cf112c2268d8085e3086c196839f05e105b6789816ca2cb0b7c17186470caa15d4117416d857205b28b1cd53186505b60b68bd70056029c8b190f51855458e0cb8fed1785456e130825b063105b60b6915b17de112c8368bc8a2c343d45fa515b9ffa456a8afc61d08bd457607283189e6f0a2c79b515b82da154c5e6514381d6450a8abc2971de905b6789816d17ae455c5fc5153a01a30ba0b6c16d22b62f228a0d00d17ed05b60b685530c3a2f1c778c567050e3ffc2f145538c3a3bf20d1c24f0b5105b68a981a3015200cc7f28f49228202a414c81f91e760ac486c844502d9068e7788553015208cc79d80eb023a068a8a9d15317922fe48add00d17ee456630a8efca2a7454c5eb91578a66403484d8c2ea2ab00541145153a01a18748a98ef5050239028a9cefd17a906760ce9151857a384a091c233057207e470980eb02453d660cb8f5902593db60988f6c9dd3001c0f88ee90235453e262813709a1452e07280cf024d092615e819d014d07f60fe8248886f07e48a5425d84ba10da042c1970572029c0528011010a049a8a6c1470375452e1a6829704ed452614e815f203944ae1fb910e80e701cc89551478ace0a1c2f151458d5a08ca448c16109d1048e15c827f1dee048c44881a2a2870f3c09181a2a28300ac00d8eb0822b37ac68c811519a144fe09c814502a632927e9c2271fa53e6e0068f9a83370b7c1718230806700cc0cd513d898a05042694f65832e3d94053513b8d121a2c01b841ca2730604094513782a605446835135923a195c5724b958a2614ac5ca51338a2614ac695513182a63492897c689083944b60a68ae8a257131c21d5129898a12fc669512785ca0b8409545218a4214dc70151258dc213e27b7c15d03023dba891c26100c54486144911d82ae01ba88bc15700ed44560c680a49d330bb41154e179d32385a889c68b01e20c62887c3a9023e0eba87dc0e502111d9e37f8766a1ef198c87d507f8e2243da493d07f03410da61b48926a017112c68247698526402a2eec4390bb90c7e3458768834b0c7c0d250e18c463fea852c54121c137a62298de897cf0a345f3468381ee1a0a3c0c0390f012de614d8b78a11b006c8524f2b81563caa817c453205d418e14b908ca033150c8315001830a3c1273bc13d1ced1a4e2cb86929a630cbc6984ecd8ce6400257bc0e91cf51ab634586ac8cd719ac57b487790ea20fc38888769ce30bd41154dcb889e424a6e4c26500d5370625f84f69b7340640924daf9ce2181a6bdc32500c9352e30f84618a56118263ac0f701b5010601180409813112c84548b581623ec23a7c74f1b7210f46e088b51e3e30225bcc01b04ca07e42b7822c8e9f35ec45a8c090e9e2de47228f0d1a96372c3b988c118ea0aac7fd8d130c4636bc8068dc89b8b113c80a4d0b8a66426a45ad10f0e9e3c4c5bc474f8e9e372c766844718111d3e7668c09222644546858ecd181222d463a80ab223a445c0409121223237140c68db30e9e079a890d117010244546858ecd181222d463a80ab025e3a8c2898dc5210636bc7fe8d7a916b3b3445a8c08a23b3b34604910f0a1e445c0408ecd1812445468580ab223a1e3c6d7911f8896117288ed1151a16143c88b8081031a371488dc44d08b9445e766844118113b367668db91e3e10f46e04ecda22e01b40108c75003e44547668d0aa2331134289845ca22f40b46e250f5889a43d288ad1151d3630227f6c1311fd904560988114a22b3fa4889c4451b814446219845c9fd303e40a48fe8a21f22d463a44b38f5612cc42d510d897e114421d510b8b02422a884c53b0f21441e0118896a20b03f47f451038042113c71a8043058e117a45ac4471b961104040844f116a117a87ac52108b93bb62278d048d4b113c82a4089811209e226cc4d909110ef61de86a506863bb417541a5a1ea06947f74efb80763bea44bc451112d44062ba8443091d400e07481088ecf1a843b390028d7f1a8c35f50ff827204f461250fd8cf23a4287dc3770bbe1af287cc65f0b4619f6193867c835303c40d450f7864619741b086a307d21d9e3b386bca1eb198416c42f38ce60bca879c72d066e38da725c691185d136e72584daa1e30cb433b822105ed43be20f8e2aa1d719bc87550ed819603722bcce4b0af143ae198869ca1d30cc433782f29f53114c7d44759866e1ca43ac4f2b83023d6479550e7828a01ba872c3350211438e3368404a1c31bb40c78508a1bf24d4726806aa1bb090413550db86720c627f0c4bf1fc1436600d82ed04c208a286bc019016a42aa86ac52508c1434e1408ef4a1a3058476550cf806e005a866c2ed04c608a273ac3411ce9432e1558f389ef311547bc50c9862609a2863c73103dd43163088ffaa1870cbc17850c181f606d285fc03100cd42f6249841ca177149442150b98e1626ca7a6c00b1e9942de21090b58062106a859c0f70a1e07b2858c0cf02fe049a857c32d05e142b614e90ab82c6022a854c2971261429e01b8e2aa14b096c0fb8228a1470a9484650a18ae615b432c509f814e0734051509d865e042a1cdc39b0db5426e3118464a1330d3413d479188a61e4284bc29b1eb93ea60128fa91c694256116822b03f60bbc32c407b829e145c25f807aa12714c422e4791804a1e4404990918926) (ReplayFast.packedGroup 6 0x3bbc5948bf102223bd415c82971c26302c03c84628b6714ec79e409b80e601040c68c1901363aa401580371652441c605409b8082061c0c6807317e2044405781cd038a027c04d8b2903f23bd413f82971d820d5c7a5860f0c9e129c6668c0b08523b8444785b318351d1e85680808bb7063405344639a223bd414b8ec12216183a15dc6030c0a1732039c0410576118c5448b5f01563c8c0558f2b0e8e2d942268519169612fc82384cf0d76176c03990ad19692d2e222803d169603f425c4b4b892612645a58d7e96cb111479580ab1b2632f429284c5099e1aec8568d7496bf2a2430e877b151218748238747088a161409a8d5e951340b42228f2b15121d1c6718b478a4a04f47514a89815638046d9801f00d929462b382912125279e262813d09a1118e0208463057516b6249850c88c702ac2d68a891e4602ac0c58d0308c629445278e1706063cac2228b691d52004c01b8b6508520ae4856911504fe2d8c5b584ab1ee61aec24c86ab13cd2a260558fb116dd16b605591811e46118c30e8a89006e10a48238a8900263cac055818b1e4a2d1c09a82b9215a445413f8b7516be3b047b986bb0ace16b435589fa968f02ac09a82b9222a02945a38b9116be05d47744f25888a02ac7928b8aa303118c8c08b932306007c01b889716fd460e2318445171a3cac5a480ab22e202828c0c445171a149405590851b662dfc00f844b081a116c2c086250c462e640ff8b9690d3043c43450ab854642aa8b1c28b21271aec2f44a8981563aa23a3c0ab1e49118e0558fb084cf099c572806a8577010415d8463089611345f7874717e9118e15d804117f2118c80f8bf488c7118c80a8bf288c72a245fd861908c53ed615c860a951306346a942bb9f6a424c2258041089a0aec30e8a8923021dec8b151818ef63032544c0411f6a424c225844d057618745448037086a00f466684651dce143c3a38c2d0572029c78b8187094e11fc27490190d6212a42f24a89981e06346a98ee718290aee01e8a89150e304c6158037199a06340ce84a31c260aec18c9181184a1dec30886250c4630cc61785410dd23acc3c35181831a354c61991758c4a3b9a8b1c7471841424e8af80412126407c6155093a02a30940c6909322c5134e35d814309a53ed60208fb5166245fc8ba8b2aa2ff14948bdc61d08c945d630e9047165a063423285311aa62cca8b6c2971d81459e0c0808ea29b0ebc13a83aa9f6b3ecc0204ef3a1fa0bd433984e882db00ac0578fb50247006c0819122822b0f1c1ff40418246010408a816c9103452465c4115822a33dc77984451fd2362208acef3022a347c09a916c822b220408a8ef2969700dc6664115822a2d2a845c3dd1e9d045622281152292453208ac445211640d40888114a1173fa46f54881a2ce3bcc84580fd020e45d465181972292020414584451a3212240aa888d110221ec21480830f1d45d606580d9027a111468c516d998a33aa8b3cef31fda11148a69149169545367f48cd096972d2c0404cc58ace0a1c662508b9de6347c7f484451bdd3bce5c48b511de62e142228b83097e01ec73e8081026e45245a14f4f81f64532779c0851fda2d0a0b6c04102462ca45e780c51e9e011600f8ea88083048c0b6804500823bcc7a2d02d19f53bce0229175008245ec7798cf5220e33ea779d16720d9361e87a8d92808345d47a28045008200dc6c382b91c26065c64e8ccd092613fc281844519f214943bd84c5096e133c30886190d1a1ac439c8d009b0f00dc66684930a663ada020c04119ea112c84585810dca184430c8e5d1a010106779804120da112c6c38d53032e45b2779c6191de501067f480f9008235fa8bec6151c8145d60228b4d22ea45ee01b8ccd0a6645ea8bac04522ea2d328bdc49322ed45e60a484d6a2eb41bc5b24f45808a2dbc67f80ff0a663b7c6c280371e8a333620c841d0b1210c206dc58f0839011602280db0c3a161409a84450ef633b222cc4310835036e0228459026a33c41268ccc808b116407c85331dfa01b45a5909b0c4a000c06d84bd008a09340d2517383f615627b6c41d1e8716042d44ef18b02106a5a5c06d028e2d2a75bc0ff09712d2e0018f2c88b311645ab81350b0a2d2a22cc5531a162e5c836844b16fe00dc2c4841d1dfa124c22c91768edb007414c8eb68b2f1bbc357454f8b2e0abe2a7876d0b0505b60b68bc90246031415c900720de2fba0b6c2af02da048c2c2861d018a0ae480386e517bd161630e8ef087b710c442442af8572048c062816d0c3a401c77a829700f2117a0b6c123018a05b45fc8b3117d20ae48038e3b182507ce0fc829705da08c20b6cbf90246031415c8ef50146401c14b801f182601e437286111e0e182a091c1230d0e1a247a1412382da048c7898bf082473c4c8b9816d011a2f3c0918be10ace0a1c7b68c0b201a306c30b824f1c8638cc0d182d305ae17540f9858507b60aba7b6c16d00560ae40538175179e45d460c84510a3a126420484fb0b021b84307412382da2f3c8b99179024600ac8068f6d183545e60b68bcf181645d460c851d093245de07d84b8a2eb05b45e7802b0572029c0cb8fed17753ba61438e431c6610e47744f6d8c2e157c15c8ef5014e0a040ba81970bc62eec21c8f6ca2e705b47898c1ca2e305d47af516f86e606928b6cfed196d)))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c543848708c635b2444c45700822a7c443c44f0042220e2318e348f4720dc71e4777904a206c1ad883285430b8484b405785b21a4c3bb8754809721e402b82a123a20a04025810d9c7a2a1a025c04b0c3a04347fd8a8c821b14cc8bd804a80af1e8c086404d80ae013400b410d8542012c1709097021a29cc7228abc821b0a840258457021a0f7443c91d1060e0bf41fe80c10bf6208a41bc28123a1207e2968ea11a09043608687a3853e4742086c2a114da04341508a6d00962ad41b2c28900dd0a8626e804b08ae01041508a9f110a161454742a18caa191c02582a1090e1e8c40f82010afa0c1c17e82e305c2474414e83fd06ca09fc1558d1286cb0b8416f8aff15c2159c1ee898d133a0d9441b481f910a40dc56147a380962ae48e882990b0a2ab22fbc0190caa191c17182df054608c411482650ae90a8644191d10096221444385f7060e0bf41fe830904d21944323828105421e8c40f824d04a62ab45618ac107ba187441188390c5a1b5a40fc2e105be1fac3f6835b103d1e8e5788585157917de18382fd07fa0c2413486550c8e0b7c5258a4d14a60a0c1ee88010f46208c41b85f70af9221e22b80c309ba115c020488585c23daa441c29d23a1208e17082df103320644118367107921e617082e31f450d961b2808311a5207e17082df121622a404187ee8f471fbc104881888c70aac23144dd85c60b848124487803201520d7c2ab04fd04360978139224e2a8a02ac2e305ca3e1a025c10d1562012c52780551fd22b42025c0551562191c17e86570616122c08480fb111a012c3d44055a39a2ac418382fd0a72100c56f80fb00aa473455882fd0616042417082df035e2b1c24383ab02c22a92243c4df224e2a920d7c2e105be0f84441888911160d9426f887880ab473422b8055035e1e8c2a68445018906be02a8adf060e0bf420191cd08ae0b7c24384dd00aa0c1c17e840315620b7c8e9898905c60b7c17280190152005c5488047110a0b8c1728019002e113c00f81af01251376025805515be0c1c17e8403239a115c16f848790320b7c32382fd0d36153440f871109ba208202ac055021b2b5c226906d156101568ea91cd0a722ac432382fd0cae0c2c16f84871322012c527810d01fe221a025c04b00aa3ac23d1cab105fa0c2c16f8a4f021a03fc3d151d595620bf418582df021203ec3d151cda39a474e5388e9b1561474617182e104f947362228ab115a214b48e686470cae123c42851cf81f21eaa8e6cab1239a2b448e791d11fd2293a8e8c0a91522113c6828ad0a39f47345688f1f14e1473622b84450182472e2218040954b3fb455251c99c7a29c28e3c447008147160a79038a387152439f51c18cee1962779c32f1de546fe0cb8126a37b0d340b951bb82aa40e24b7c56112dd46e607484aa92e73fb45e7496f92de243c2ce8972a36f12fc0a084d0a36b158c1084cc78272331a8d9c3af221e05aa7a4c0591e9146c6308845ea29705848a545218a5a14828d7c52f1bd527fe19c8e8d03c924a62cc8a0513fe16744944e579cae194c24651ad8d2214d425e51ab9e4a042a85fc22b1f3642fa859cf5f0196279c0ba90b301b146a678f8c8ca34f00c42108418a1db0b9c8764a1b94361c3450c51a59d36346280ecf1f188d37fe78f8b8c972b059480e4b8f9bfe37a46ec475b8eb60222465c37311952e2e5ca8b8b0a3e2e3a78cc1570d6e3c620bcc1791871468e35b84d6a343108c20c519f9b8a349a8cec64b090d466e24f8506a33305ec5715197879618328cac53d08f5464e0cb80a0a3230aac04b50119e3e355276dc161202116b60ba85ac96970b7c5a5410581ca0412385c6e11db61c143858862a31f055c09f8cd087cb1d441f2518d88aa10ea8c5c4fd0c0d462633b8e90a30f0aac21b5185871e09f252fca5f14ba0c628c1cfcb094610728c0c6b50bd1459e0a88dbca22b0544040510b8bc610d422d50bf871e04aa855c6b30a4e054c26b50938d6a21ba813d06901013ec629f847a9f5710e42674f7b8ace17a27a4ceb115c93b2e0c2815b1d953c960f780e503d53c8e1558fba9e130dcc3ff4eef8a8a11ea6b4c423217d344609c8c3897230ae47d34111805602c403c4041808235a47778b911a220ae40888db719813bbe6b48041172238f41408be7052601dc09c82b9213232aa774c00d1f55384e30c8ee69b6722bc5ac4d69808235a46d98e131c4f39146ad4e13808235a46d9807702a204e4040906319ad36ce786804091231b444484d6980823c340208db3172238f41408285057209e400985db205a35a26d9c0411e1a01045c88d11050a33c44f282810572426483a8cb29a2338f40204b9180822d968698e3c85bb12fc81341f585ba07d25afc3e303752b9e15c8ae696970cac18c446385c20b8c13f4111850242644f240798036389a039c01d2155010603c8073008204440558f2b05723d2488a90071686334c8838cca822301e40398041177611240c08f7b22cd01e6020807901563c8c02080791e1201040c6811100f21114055807316961314856846301012d2e6f582b91d52401c00f88971b992a2626284638286409a088c04100f201cc784844522e237ba04dc0fd027a036203cc07317e23074020807917c20ae404d8045200e302c88a88971831026e0578cc5165101e603980410136) (ReplayFast.packedGroup 6 0x6ac18b8c61191a2a6430b828d0bc601bc21c82b7056604bc57281e702ea3df47634187868610f422081f3030e09aa1b4cedd0ca61642135c99d181a2ea4135850709262532135c2ab181a2ea40ba9048830f10f4220843f03e6309405d846d08f61094611855f0686303453f8a7d1f6e2c0401581871fbe30845f984990c2e28ac0878123056107ce05d846d08f610941a1843f087a1104155864b03e6043c449848904d50c5e8249091129909ae50f8a170a2209ac7db8bf51856185c614426b862e41244a681750926141c1358bf520b230aa18bcba1175a185c5d741f38176110421e843f068611b423d84250c960aac00d83170606040c1308123003e00ac244889706d2124c76e894d081619143298ba1086a15d40f98bad175e185c5838ba286d3227c19b833103da2df40ba869720923a945d5431788da0adc8208441087e02ec236847b084a10f41b4831705662b92135cbad209237a40ba826a862f0c5c075436980363ac4028916481d70da400d8f61064a08fc075915a8c9730446098bef14ee29d42af82b9056e0acc572864b086a228400d871f073122866098c110c2e043c5ef88a1145a093c25a85aa8e3f0c0c53a8a7715ca2e946098bef1822185c1558123003e122404c8a1902ea149c0f68eb318290e6615b82b315ca0e62325ca7517de304415b8a7705662b9430b8e43228e2c1c1408bdf17fa006c0fc90d90733419419280eb1ec10c5e18b864b0d0a1c7c76988b284d7141c61440eb860609ac0fc801701d6033c0f681e702e20e641c3827c93670a1474249a58912043c44989d8933f275c4ea84af13b9266e006801100cd25de5f389e4923b3d7c67148b199be3ebc700400f8026003c03346d5850a0a346b1446d88d20e9605d8ab086d30f1c1e981ec868702ec85b842115e20d0c85b82470d1210840188419087e10f405d85450a7e11b41b4806500360e9485b8421006210642a2853f0c0a02ec220843d087e1a24123834308da0da4032801b0b12043c86f88b10daa24744bb848913b525de244859f13b1247624489dc916322c45068a050e1226ca458c8b10e0a1c6c50448b1936e1c044d846d599de30c41498e1087ab1d843ca8a3c86d30a0408181d5116244d448e83d5079a1914327869b0daa0eb417a83690e9e254c43b47958ec21e524a9c953147a1d844cd49538e021c2437d89ce868742dc2108031083210fc21e80bb068601e400d8eff00ca019c75881011d3a0f1c1ea83cd15e215140ea853f08da437c356891d0426005c322864f042a1b541d7836912c21d3c4bb8952868742dc21080bb15e22b14220843f084202ec57f82b9216e091c0188419087a151429f846d06860e960ed81cf15ad0d0e56f806b05520d6413a803100ca003412381ab13fe0e941a147958e2a290a3b0c71b0e0a1d821a1c06b048e162430290df04d60c6c1a18795139227444cf89cf0df60ef23cac9b70f2a266e38086f913951e561de899a868712244d2879506861c6c3b0c71114810d0e4d383b307d21d843ae83430d4628a23cac3b90e0a0fa41de87610f2a401441849a5a1be283458183bd13492c0e3848a3c93ff079409589ff07a6444a57fcac5216e091c34484210062106421f843d088202ec0818aff15e2151429f88b1226a24741e686450c9e0bdc36a83ab05512bfe0ea8af18c0211ea577c6fd13811c0e37c870313852b7e1858657094d2b5e018806b03ca0ccc715826a92f30ccc08a49778e021c244aa495392a625dc37f8978958b108405d88029127224c2af856317d12b067468490957b147486046a782ea2b8a0fac5510d4e07d255cc51113cd2ad60be8f5e956310f4556c48910812a9624c85111b810b760aa82dc9547183c30586e90c6d2a7e02080be951b0aac70f4a8b820e1e82047c185011d2a0629689e694e7065c2844a7189121f02536c3411ced23362a08ed88aaf00ac05342438486155c2c848c98b4a3fba463c71122dd22c60f0833520051c7e31f919c86d322c41b4871f118e0d74464471f86de0d8c46640e781ce1c7c4e08709146d293e040906d19e51c7e383871f13a1039e38d87190e022712050c0e501ce0282525cc01027a2eda4cecc21175237a4606483d8df220f24c6c2b91f3d26262958ed6922b028c1e980a0921b24348988bd4921b05240a28c229117006c116832d22b60c948b548898a5e2d7a3f4c48301da03523d1c66d0d351da63fc87ef05921fa22e7c6151ffe1da2153c0370835082e17088891116263484b820b09ba08368e88f8914e1082e3088989054e0bf4184826908ae18941058431041a09340258651060e162430385cf0dea1e8c01f8a8b210a2a822e7c5890c0e195c18586e9094e107400f8042841b13748e88f8914dd082e31186250c22195c185820b041a2b147c685891cba129a106c24d0b9e156c0218005106e08322e7c6110b9d082e32a86470af6082c56042a78f463e9426e8a748417093416f8925122a082c174890d1c7a2bbc1538a8493131e8c4c4498d91120b8484b898d1ff621e4547498d89ba267443c898c933b3fec7228879152126367fd8a669313137452248d385c60b94867488b9112234c3d1888a92172c648068b0291171374445844f202a110c53e48d389ba012c7db87a3205a2a02454c02b1d61222e3d18a669113115c4448a610082)) (q (ReplayFast.packedGroup 6 0x28a467980451f6e316c22784670406282e80a8bb684072454054820288cf28a46798045122a2fb40548ac9158e099477f807913360c940c780771b6e04bc0938cb484070aa44bb8802808b011462d802b17cd0116601874f08ce22c4054851b1b960204022806b01ee37a46b78031040612e2233cb7701020114233826518061d3c6bb80a9087e267421e8d730db61acc86f86911415300e5bb8081008a28a467980a90c623bba5f3c0a91d51119e233808116ef40b44584467922a2fb421f89771d0a119a586cb0d122b28a467984451ae62ddc62d8fb71e5624544584b77888202042278445202a35ca514ca291ae62ddc6014b0d961a2fb2075c42101d635ba527c0fb097928a65148e9b17d928a6514852d149e2f9c5f64a4f9b8a316c05cc457238d02a605c8a4f17da02dc0548080980f14b45f3c14d1d452df629386b3227902e605c8bed149f293c5f340b996c62df405c808096fb2d7c6b78b6318d2293c6b98c0716fa33ca634cb63149e35cc05c8081085214946e28c5b015600dc6668cf309263ada05cc0b9015a33cc7a88c5a980f293c6b980ab1b8a316a527cc070102293c5f68c69015302d40548cf320e2316a634cb63149e2fb46348cf301562dc2634cc0718070204601906c980f293c5f680b916ee33ca527cb0d0102300c8168a4f116201dc22e81390a6232d4800874e9807115c22791cb18b52f9e78f8d7297bb3c7c5dbc4431ae52e3e69d809296fb03fc29484b9092638848398c5a96ef3a6c5bac44117d928162298a0496e33e6462d4b5f9f4a2d8a58ccdaf1ff12c3678f8467887a35ca022c421008903ae21e844108ce11a46b98bed01d63e4467940eb9f6e03ac62d8fa7205d01164588d6f1bd201140588c5a808b01144584915957232d2022cde918b6011444b40a18056340c0328067122a028486d4b03889e2b8c4a684ef08b90fbe10d83ee9603126428d84b695ff04f48594af18c8219342be44ab8d5a005c20a80f309552bb60c4818f22b52af63068607048e164251ec0b32045261e09986e292971534421494782f62af213ec9471b3211145fd894b1986251c6cc8e3d088609f24a5c9471b3211146db8bfa928f251c4a58d9e928f251c5768a3d130d2bb66808aed08823644776852d18d2279c7f28cc295db34047f48b70947b251c2208d911f6e3714634494b928e252c265498796e2251c882894b827a055466191490e9d25162448944928f3c7c5fd427d9b4609f4149874f20c634fa15ec2bd014d231e17491b48d871b0c463838106f6263a463c6c312ae0dfc4a346c386ea0de41b8894a8d831e3474446398b46082446343ef865a0bca1f5c6c10c721b0a17cc3ef05f20faa4c2c37d06d626121aec35d06ee0dbc4c349cd81ce1d864a98a3d0ec227324bbc99d17ba25dc5f64aeb8882010256fc037200e176e2ed80c495af09341298cee958b159c67749538dc2254a381c7050e0507f615981fc954b14b48994a11876641fa341c683142107ee2b681fa953702b402045b3831e16ca088c42502212a660768fd89487082c586409588a60252520d169212928ae2ff850494531104040499d933a020421e8dbf08823c7c603409b8196026a50bc451154927fe29284d0933b115c4ce89ff16ed267622b804118e6113c22f8d79142e413c4ce8dac942f115c0208c730c2235e4227845d089e117c22786250e9e281428c88b0940b00943748f070c0d27fe6bc8081008231cc227845f0c2218943a789ff1b5a277460488b10b0239724ffcd7901020104639844f209e371c22f86110042419c4f2c2ab1c512776227901e93ab340c0c58e16933b40346e345578572065c2ab48b19162267460189d518e201046ba8e4513c927260188078933b2674458808115da2bac4ee89c91a1211140b68dbb1b8a31c24eecd47116202042238dc30b0a35d24e4c8b1010227248388c7093933c4c4cec99d1b8627242238c02939338f44e48c71133a370c6ba828513c907ee0fd8ee2933b22c40408d750c3a26744ff8c0313ba22c404080ab1a12154c6ba49ff9c7a0a346ba49dd96ea277463889d593aa370c4588081206e35d24eac8b10102113c4ea49dd93ba35d44ff8e191b5127fe71d89e58ee6351a4eec8b10081275622190151b7527267cc8b74933b3fec638491d87c61d3a458cd750882300c21f8dc3051a10f47428dba91430a4c03747498682425a38fc417207635c2329c0b31edd192e225901488db02ec21283a58c6a3bba1a1c2971eb909f614a82891b4507ce07584670749061e40082d10fcd03ae0c38343087e10f415580eb03e609f478f8d13191d09f678f8dda83e703ac0c380bb068610fc21e8fb720422c040f98de1199e376c28891b683e73edc0ba827d03e6247213ecfb7116103ae15c8187068610f4075827d07333c346bf427d82a601bc140828d05260a546b78d331aa207e465b827d098a39d2075c0bb088210f41a1846d08f610940c380eb0c963b4c155831704d6054c548806f05020a4c14a8c4b0732316a325c2ab1a26192a1ccc01b03f243641cc464b83e609ac63141f3899604bc0f9426b851a3a120f9c511097e114424c84b90e9213da075c2ab03e609ac6898c6115362a64645828d112e001400f82b7056638cc5728c53024603aa135cb8f191907ce0f9855f1e1a36520f9ced30556) (ReplayFast.packedGroup 6 0x71c1f880591cb2089c2338b5f03ba0fe41c990d721e20e5c1dd811304fa0c5456a8bf3064a019c27888e10fca16fc6ca86910f9113c609c812919750eee16f832f06220e141ca88a7038e0fc402c8e590432089c2338b5f077643c449743bb8d160c9400b81290fd1044e453831107260774417831100b2119c5af88a703ba0fe41978e59044e43c41f881c7072a0e141cb8315024a044c3e0412585be019c4cd802f064a049448a83ba82271f5c42a8857104e044c2df812909e120be166880490570b346ca4829827232f23f2c7e511f21c4c47a47e58e322c323f1c3c708051cde1e586f485b70f2c3948402826344fc16d8bbd02622f4202cc059213919e65fd86b317f10166188839300b234c433c8737065e0b7c276810907e2467457244ed803613b23c6c94311b10166197805902110b6e0a48e6680b31e341888395072e078418a8058847b04f45da405986221e3416d8737047a0e4c1ca838500b21f8c5f983430da90166188878d00b20e4c40147e3a07e022a39ac01901150b6e197873505b51f6e02080c08f1b077445342db96be0b6a351c2931d090b6e1888393100a0c441ca8397062a119c02c8737047a0c441ca839710861efc42682db038e1a8c2ef88528d471cdc11e81451a4d0b6e1c98395070a0d6416d85df1b7201d434d42db90d620ac3ee870f0cba1a8c16d878d0fc91a6e87f8cde88cf19bc188832f0fb61a6a02cc05911ce0c441c9880480b342742338b5f0fc6239c39b823d06220e4c1ca806100b2022c6cb8bf305263ae469b47e391ce0c441ca83970629119e197810b0622229c1f881c703c21f8c4738393072a0e141cb806100b220a47cd8a29024a2454233482986220e4c45390d703c2239c39b823d072a0e5c40283150da91f6638786fd12f91b5636a87d88fc70c4419787db87f204223eccc25050e2f8a39bcb5f06220e541cb84e91a620e141a144ed84b628a211ec2df065e0c441cb8385072a08f448a84ed0e6e04221b6ce6106da2f040a68ca686db0db4730475f80363d34033473783c207740e383f115ca0fe409483bb8a120eea276c23d122a0c441cb8395070a3f0c0f081dd038e0fc41fc812908cf14245a583bb8d0a1a2c2768aab162a119c1dd423d865e08f439ac1dd02111b06226904e86db04dc0a08bd486d72c8c5fb825117b50c563ec87c0847b427411e831107260c5469881f7003608b218ac311072e0e4c2fe836b0e6a0e54223832f061a0c543088385088618ac3148403038e04a41b64645827a19121b6c36d0776119c3e087d90c8b04e4613446788ce191408987c30e1e1f2a322c8310e1e20a2233c7db0e1e1f8a1ddc7c9105e044c3f0436d86da0eec278885687771f6442c87c30e1e1f221b6cce10ef633621b5c311072e0e4c31385fc847b0c441c9823f047a0e1413b431583c21cdc201431188ce0c4418a823f1416430a18ace6d065e3ef418a42db87760b6a18ac32f06220c341fe81dd21fa21641978311061a0ff40f090fd03ba21441b5832f06220c341ff86f707fa071c23390fd099a0c5448189a90776044c1b686a31d121d7c3c982f50cb61f9218ac36b099a0cbc188830d07fe1bdc1fe81c703c20c5423390fd0cba1b0445585a30b4a0bd432286771136287c39585089157077437b84cd0cba19f43c2877f104e1f961b686be8d8323ec48c83bb02260db435186c10d7d0dae188832f061a0ff40ee81d321fa1f0215fc8ab06d6230c45b82bf00891f363e587cd0df21f2212bc327046a095a188c7e521fa0c4420081dd03a61f02505c215043609da188c2df14160c4475988a691d723bc47585a311591f961978a4b0fc9250e4eb84cd13bd1f960978a0b07922d8c23387e5024a229600a827e8fcb04bc77990c31ed61d5a3ecc8a510b113ce0a8804489e333743488ce089db13cc27887e509da1f6242ec943116113c627784f110b9282e1978a0a96c70cbc1e38a0b94162d2a122c3c7048a2d2a5afc32f1495036e01d80da961b1c3c47b4ac9978230140a18c22949707840844a2983ee08b2505c63f05e9219e3378e7121d11d5e3ab886702a6331a433c75714951cd639a8e5e827f04fc0ab8cdc90b730140a98dbc85f70bec04044f390ce216c27987da92ef1a143438738919f15bc2e9436b91ba233c1b588b6922b1a1c1e58b4a91d304ac0cf48e780ba386a453c32f021105a609681688eaf054409d8756914b13344284467865e0f1423383fc9147228c45288e709e623ca452c4f109de23a2451c8a5114613b4453446783a6071c19782f50c82402409380c705ce31d2101c6bb02aa2392075c33920fa016c8644045808a22c40758d73040644640404203808a22c40758d73097e1444268815316e903ae21e8081008a2dda054ce152055011602280a916be35ba054c0a9145233cc841804516e22d8a022c045161a0202022c0eb0c2228a467980451f6e3fec62d40eb945233cc02280a9040635dc0758fb10102212430f86150e9e26742218541217635ca075c04508ce03ac0404467945233cc0228fb718b6113c2338a0b1339119e5148cf3008a3edc62d844f040641546bb4203945233cc022891517da02a41018425084602045ff90151c7a35cc140853b00ee2f746db812f12ee32d400d82651e66061477981e6840701145148cf30152080c7d880808407))) (q (q (ReplayFast.packedGroup 6 0xaac70f84431879209e09c8153197639145b28cb08c671b3c31985fc90470c0c17f81a68ffb1ff44ab86f912a91ff638286ff12f51fee4bf89590e2225f209ac29903f204d43b647f786560ccc11747f585a638f23f7cf0d18811fb60aa86bb09aa10e42f047eb897e1acc79447e58196131481447c1861a0bfc1374255846a0b1412a471fa222133a1eac4bf07a919f601180430b36302233bc031084601a232bc2870089195615c8ade8ca30b4c5eb8aeb18921104222919f1a3d163e3c8850f223d0b4e14682d305122674142858f19e10d3e1a783428b1f418c2c7459f893a10722c7c07702720442169c2d3050a110c2becf1f19d912363e382cf0f790b4e144844305a6428c24644dd8ce60bd2169cf1f1a0d04d66a182308223044464e844719521104651861d15d63fec61a4111822232745d9828d1952110c26e41119c7a2ecc088857c807700ec2c7841a822304d464d8111194e32741278e3303e2167c311858505a632a41558f0e8b3f04d464d8651193904d632a859f089e04d461a459f993a04448278ca68223195c2cf8c9b0cee19f46508c9d02223ff465141118b3e326c33e8ca1022218bc61a8d13055607e4761827922da183236bc7e9046519f680686568cef2de46544657967e195c33b80411f3230d233bc4410ca9195e22386559c7a2eca2cfcc9d0b3e19467228bb28b3f167c2238ca88c8f189c7d445f78b121c7a2cfce3d176632742c2857d8882328a2bbc6bb1ef513c6071810889bb3c7c652448f8992123689f8076890314ac83c44678d8e1962231c5490a9a18a413843d580e246321b3c7b50f8e0b443de43318e423fe2188c1c721f506b60d683b6860f0cdc34c42fd87a63e0a17bc3d322b90b8e332837305b10b86198886681d70ce4075805b20fa080418981a50b2609ba16ac66f1f2d099e337833105ed03ce079904a84bf038c02c425788723e4a017c257005e00b4133425780ca019c12f8ae4841b167c42541af83ae272a04ad0550129059e15590668227083408988851575049621280bb1f61044e10691d10402195432384dd053a2b74563857d0ace0804323865705be1114247905d132904364a983d513a5012e41b804a816f00dc22c407f923624f437f87110e2e28da028c65d04ae1be43a6878b0cf9012e08684dd00a2043408986550c8e0c2417e82e305c2012c52182d5162e18c456e826f0d32094c0b3857704fe1804188847713e9012e028810d02260c2417e82e305c209bc0d7807f15b22974585804b016e02ac54e80210249059e16f8ef8816f0b847b586550c8e02da03fc1af05fa0c24028811304de043430886550c8e01fc2338367060e22140b385770fe90d9e308810d00a206bc089807f08ce18dc17e830904de0b8416f82530fce1fac3f6848108c60a8c040835b06ce1fbc39887fc88c71954323857708c62afa240c2530caa191c44285770d4a1fd443c848088cf3904566407f80fe2b3402580ab0d4a2a4203fc2fd061209bc16f8ef905fa0c2413781670c8e19542bb84670856157c487807f1d62234c00f89091492295a233c55f1249118e2b087f4816f059c2bb8cef0ace1fd2028c10d0226195432382fd00a2118c3158631016e2b7456c86990ca209f2231c051021a119c020848d08c62a42246c4871595014608684870226184402881af091a176410584f0891b121c24680b5009613c6579846388c6344a246c487003212340db8883003e3ac2246ca430caa191c2ba85f7091a157c14e8808891b2c2c2c28cee835f11040864051821a044c0288441003222a454a40518416176443c8050821b043443c81131c7a29e45428a670d4a082a086d1c90c22044c315810d09e206bc125848d1e1a2a141278a6e835f0b8c17081ae8ca31a442ba855f10d513c654384631c8a2b0c246824b05a5123600d9164821b18c431581130c22472408684f1091a29145318e4523022934529829723a1123624682e305c2094c0d7c1af05a50c1e184830705fa0c2c2af8a5e89e3157c246cf0d150912062af8a9c88cf17641058acc86231fec3fb85950fe9014622280190caa191c32b8a9d0aea123c2af89d91d6201448b28933049e2a3a16ac20b14ae18ac530416795ae0c2418382fd0616297c1278a4c82271844313862f0c5a044c1888a4302ce21e444291d1053a0b5413e8abb158e0eee35a8f7a85ab16147fd8a8e82cf21e4089862f14ae2a5423180211c6a18bc5668463022618b458886110c4e0c44521843505c20b7c2f28f8505aa1ac435a8b0507b202040b383aa862321e41888e3d14f10c4671e8a67110e2912092c1af20cd044e313862f148618b430881130082006c13291690ab60b8c16f8229201a164c17081af052e0c4409291810dca2b82092c6e51215044e316862f0c4e18440898041024a09f45488acd089e11142308ad0824b403452186510c8e0bf417182e104fe4744155829d022a1b5c092831195e6344c54a412585c20b7c0258445016a0c44092874f1626208c35d831590420d6c4184125824a344c570431195422a4c092c3df1045044e308862f201a044c71e86e514e9044e5668a791c8a2afa02cd09d16be01641888395070a0e5c19788a703ba071c1f883f91cb243c41138113062a013c092431589d219dc24684811fa5044e24482df065e0c441c28395114e) (ReplayFast.packedGroup 6 0x4f460b4371869a0a7c80d435f8ade0dc45e090a306bd0dc684b83410ade39dc1b8435f8ade110c611837517820d7c1bcc355212d0dd63a48e7686bf15bc2218c2306be30141ba8379185210fc0c2815518360e2c7828c30871714ac8d1437982aa12fc2688513087e306a1bac56d0ae615bc0fc905f01110d7e2b78c0517aa051c21f8c1b0886308c2968ea106bd0dc62218c2286bf405460d42e585ca034c85042058c3e09f208fc205028e047a1adc8a71426181a1a3cc1b1e3e37b2191c72d060d0c7e3f8831f10910c8642387f10b36212218fc5a510950be63a7828904f90bde244848484f30adc13f8279068e0aa2179cfab1f090bc66908159183d08f634d823d17e50b661e481c107f9081e10385df0cc6168c87c87890f0a1dbc3bf85690c7643da12cc3d90c220b443b4425583f20a5c86c4205a26e047c0aa8bd0837b1aac36e41b399f2149467b41b182922fca0d6c6751cad01ae130801b00d6003c1978228823f047c0a281491801047e89b8bca81d700b48b540e3866a0f1c17b831901d21432041c3c9078e029203ec3951cd1015e50689b70646015c4c9807d0f121d2c041832f01c6258407583590aba27f408f8a0f06f20d8446f89a705e2430c49682010b46095412c411f865e0d642ae89fd06463b341f782f311be24b4100835f0b46199a075c0e312c2015c4c9808301d60e8487e89e081d7038c4b08a0d00ae264c03e87850efe26dc4f9871d141e1cf432e874f07160e7c4d388df099a1afa071c083141a015c4c9807d0f16398c3c2877f0f061d744db89f30e3a0c8c07180eb141e1cf43a7811f11be0e344d383b3147d047e0d984cd05f20fac16585df125a43c44fe40eb81c60cbc16f8ecd11be06cc0d683e905f224041da83b30596260c4d3892d109e214c1c781c5156d038e1bb8375141e3b3446f40839d7e27ca03ec9f30e9a26dc4f9871d13c20cbc698807d125a43e44fe8219044e038c257875509e227a40e2832080fb12bc07589e880af278450689f3136e1c7403e84af13d212d444a83710106015c49680eb922e016c4274057941a3fbc2c9866105ce0c8c02b88c90b3a27f45048a030cea1554300898306b61d943a982d9040215ea041ca0d136e27cc25a88950e3a01f425789e901d23fbc1b88661064603ac3a887450ec61e4c04181ab036614a446f884f091641f4507873d125a1afc3a782cb134e0e444b040eb8b260b64100824f125a0ce486e831e810726dc25a889506e21c7419183b707d224041da83b31306269c42781c509be0ce449682750596258203eca0d136e27cc25a889506e2198438e83230f0a1e2c3a88e6305b201f446f81b3035a0fa448083b50766260c4d3884f01ca071483e892d040a230a03ec78b1cc6283425a889506e21c74191808306b60fb417c83e700fa260c48081ab0762269c072811e81072834191866106e21e143a882d90f16398c25a88950e3a06f40d581b1109e2404075892d05a20b141028a091306258404f808308e203020dec3b707d224041d883b5076606f40728983134e047e08f819f013e213a1b8c37106e6237c507848b93c212bc272867109151d56257810b13d2019c0188af6809b0ce4071804d02150fbe1d083ee8e9b12d444a463983a63c72245c48b08fe27a226fc4b5095e225480189e886b70ed41f342098b4a08140d240579326082450685a30cbe0c9c26f835b00ad137e50689930412168c32f832706b2015e16c81a50eaa1c6c3a58a0900ae0954501860113050d6e31c8a0f0412168c193837106b60dbc46f89a712c209d44c182550e9a1e2c87c86f70e3a1c6c4f98a0909be39aa461c27512c1199e12a89a704b309d44c14237846e0962190c509123d015e19082090cce015a451c1d70396228a455cfcb0839229609c8bbc806b00d4053472b914a04aa1c9cef70181021e1e5872b072626d473f840103ba072c4558603010e17cc76448ab9d82180c093800d002211c404385f3014e41dc31b80bf0b7e01a21c9c32b07260ffa123c689048e0c62239c4730b7e109a454cbc90c3a2f5a453c607048e183244dc9b1140e0d844d148878c4e181a442c145128d1ff62af8ac48ff71ff43fd4853847e0bda418c55f0bd1209e1a790a0827304e4413869b10a620c42218b4890af28bc5188711137d214e429885702721a6c2218cb91e1a335a42bc69b10a6051409c811102a2215c4148041110a3c344ce8c3d0da20fe4227902d19c6117c30888cc910b3c348ba8ce690b317fc39e48298272051408888570226216461b844f02a2011434d814502720444816882908be372c3088cc311071b44435c3f9119921665538cc11c7a0a4c0b68caa90af110c34dc13902a632ec0a9813910ae337403a8827168a1a6c7228b791961215e09c815310a6334442c885690cf0a7c13c48598c4632ea42bc153104e04e45a2885319a20514088904719b63edc7fd8c3a90a704e40a9843d1976054c21e81391e1a10fc66f48319e1a2d02413cf99104d20be3458689082d209e4178827087a472c688482f904e04e40a9807519a232ec21f869b9e1a1a6a413c139105e054c65d8831104e30ea41bca3714721c444e248319c3e3fec1618e3c905f38f409c882f050220c41498443198120c66558ef512622a3461b482f85023914146882f088632ca417cef51262)) (q (ReplayFast.packedGroup 6 0x1e563ca80ab13ba25ec5f98c251842222c8ba8c2692f737143cacfa50156101c05c82c3089640543ca48f99a260aac46082c28f2b29fc53e8ba902da2caa269c4c509a50b0e22590150585163e14f909885871e542c782c301561b94311844317e51a9e3538d528f2b163c47c87948b1f3c7c4bd858f11f2110c69b497b8586163c22588f920aa34f2492c041189523e66b082c28b1f0b0c7e2858e8b9f0a0415c89251d69163e2c7844308ba23e22c7c44b0586413c2e784570b1e25824aac629210123e622582c3209e164c2038e3d050223e43c58b370dca0ae475a8611124b090c30548f988960b0c827828f008a0a0405584070172341463082b9213204cc03b478b9f66112c8278c6100ee117c0a0861f223230dc4bd827c8e3b0dcc40d42c385861c7447c80ab0f1523e6161871d080e23e405589251f4a2c8a492cfb7205a2fd23cac0ab08ae01043c5c6e50f2a2e8238ec2c308961c743c58443202a34da3c5c71d0586115c69e804118961b94308861904fa28145818d388e3b0b0c38e878b0896110c80a8fa516d11e2e20380770f16051405c478b8e3a1e2c161844b202a110c49289338b0601da3c5c9330e3a0b0c3c549119e3e36523c5c44b08861e0c3258fb70a251e0e80a8c608e3b0b0c2038e9b017222bc225871d202a365a38ec8af08ae25844ee91091b390b0e055844b05861c743c18443202a2f8a3c1c71d058602ac7fe8be88e3b0b0c38e878b088602ac22587828f17161405584571662440c2d7471d8dca18442c28407058623e43c586250c2202ac2258911088627744aa8a050e39255680a8c20922302ac22584431f6618ca3c5c0ab08ae3ea42d74783a02a1e0a38ed015184d18ce80a8ba88b5f01045d742c387661c74225901512aa391422b844b22be242c71e8289050233bc2038c531aca18cc31686e505721e2c16182cd0c1616bc488495587663914225915f08ae110c4854829a0ea32c2319cd650c6635122c1c82902a23b2c022440f8b06103a48ccecb027123860128e3511c22b8a055c445015524060208c8e815725540558901080e23e40ac891892ab2554055864b080e23e47958447191e365c8818b8c92ab101c47c85d908ae0104325844b12aa192c0558ffd0dca186413e9001124925fe2cd80b892fb05545384959a19638d248dc019123524064ac864b08ba111c4804959880e256422e864b18a63cac47c497ba002318a4b0c04118cd256622280aa92af03448ad40ab880e23e432580ab0bb2115c020844b08ba25568af8c6081573e94055494388561fc2289d02d1b2502ae05585130c96111c66f45138a263edc325845d088e323a289c4570a26250c8e389409287111c4ee8e00928340b46454513816a115c4f3839f15fe144c74f83f9116102ae244844b08ae101c214845d128202ac4204941a02a2cea49ec6150c46365a2c7c44b209e2c0c2c790551b3924ce20388f8925f1bcc0c7850c925b010459b49259606364a48ec6bb1f562c1a48dc0b52159246605a8f3a922f0d347ac491585d2037a473c041192d0f86473827d07c20112489d0710171242e0208c569207142488985049203115c0208c8f0b0a318247dc00d1b6123e683780b891cf0f7448e478397e62f8c71d8b2a817302e43c148e182ea0aac78548d38c1a027c284478b84823ed2378c6f10d5d1dc6374854881731e2c3b880b911a622bc71e828d169a33a403b90631051234e372861d115340c402240b98ee202e42ec88a90dc91e5e5528d288ee31dc43cb87710886234a46fc2a52111234e78f87849193034485047978f2e33fa461c7f516991dc605c8bd70172192c2218bd0846f1dc411b45ad8dd216b205cc44501712256227862508c11176225879508bd02e605c845719ea112c0d9845c8b6318b450240b9888e22543258d15017216c244ac0b9188e40dc693488b8c522812439c17d15c50b5e2b0824f05ad216658c888690a741545ea481f97921f9678f8cf88f2f194471e47958c223ea23c9d11919f51e2e7d287828f132f443c2c7f519f10b5e2f4821106e60b5a3c1c783179a1fd467a4783888e345422b8cf5008216c630e8ffb1885090612085b114251dfe0208c628edf1bfc382887286f70dfc1bd880c8ecb27e450989288ec73c7c590475d8c6228b21a2cde91b2504ce3ae813306891d7674781108eab04e403747539b1e22bc69a4751915e33ba171c37305c51d3642c87428e970fe43a147498532043a32bc2910cad1d161818f528e5b017c137471d8896189422f46bda0222f82171c66505c6411435e46dd8f2e43ea1f2c2c107ca250235fc23f0c151a6e35486691c4907860f08e2e8cc30e7c65c431386060c4c137442d807a10b2185c30b0cc118ee22b863a8d030ddc4c2459d8e12167233ac33d12250c4619a831085b70cdc16d43238cd20c8a338c2df1115199e0278f4883eb1a040fa46618606460a31dc5d90081167630887948b37052440f457b8cea44022b4c28320a5157602080c28aab05f408844e5878a0cac1c283fe878f0f1c8cb44df83ba01a2266c50107a10e861d09184895f1aac732448b8602393a171c31d05c50fbe1c2909687db180c46043eb86661f8a1f3cdf1206a37da1dbd10304f90ece2298e3d08be0b0c68943b1827201da1cfc13b0fc90e461818e82871700c48d043759776) (ReplayFast.packedGroup 6 0x266e31190d4932b113488c89739846413c5f9486792e640044338993932637146114993889e413c5f98d4b04f925ce8168bf518523abc84d48c790ba231a4aac9ff099e2b241bf91b48f33110c01187991a9a24b60118c0b1c8a35f23ccc0230f3224460118911004624b44a5ce451afd24b60118dc513663172488cba51b8a30323cccc4f1b8a353a3bec28f050a01121e0c77d0f320f02331c6630ecd231e7578c211f1e2efa45ac32501a2005a439c3f90a8d21ae31486cf10d5219e5d68b9f17422e8c415c24f0506231a3c1c2a51d3112f625e82b91e963aa47608f208d2730dc630839f0089191e26289fe846f08dc34945cf95fe279c1fc852b04f915a604a8873183115560fc829b0eb617f2277c143177512f6754829f15cd101e0bd85548047110c011419586263a52048c18f1e79008e04a84071b12024403a80230c4e12f40ca8b83017e38ec35e829b212e422471e8e39051224441658081071220e20cac407012a008c0488d8916f2065225ec09100ea02542038d89097a2e0c71d87730d7912f604883b1012a101c04880e12349101e78f809084f702040aa84ca847b13bc4a640918046191c04a8091088e305a048c447047a024413d423d888e025411e8ba71776101c7db8ab91831101e04a8972847b024411e844704f702545f88be11c762ca211ec09504f608f404a8447179e155c81a8c1884f7038411ec447174d024604a8447174e02447d28b288123008c04a844714f629e40b6823d17e208040a4859301f614a444484bd01be422c0d24023812202540118d888123176478f84470ad1008e011844704f6025472280910d7902be1f1852f137d008e2ec8023012a02bc640878300ee44840a08866815f101c05785d9004602543b985cf1d0a06567228d54815f17640118095015e37b46428773136633ba057c5d90046025445a8783116a18a42ec8023012a101c2138ee1105606547db80af1d3e151c42148b58c52176401180950ee632046448527012a44847f888678102428c61c482b9c8a2d6a0cace451aaa3e446754191832206542768c9f22b63a623c1ce4518a11c966408f9118891b9672f8f328db31fec16589cf15de27422b4c5690045192e1e890968c771aa439286d88b5f1c947fc456984f618ac7d444f39bd2306213dc09518362fc413d80951a260aac4608be10ac638cc2b481f110ce020213dc095182e2fc414080951a260aac460827b17c20d041418e77010242645dd4023804613cc5d780950882321a279c44709e5160e07d8149111113ce0118095087e2e9a011c023008211040208bf9185e22d47708b30896340d461543b3876612c45c34023888e008a258c3b316ce093c5ad4023804610fc04a8c1b17e21dcc5f08e330ac615a40f88081053e3ad222ec6e90a7a14221d9cad71b1a094469a4023896202541d9845d004613cc6258e3f18c913ce56b8e3888bb117421f844117f23b84617445d807a09b40118095080e10ac279845d15ae1fc42238a9a88bb00f41368d891a6a36342c182511f810ece22e83b3087e11045d7445d88ba110421f88b51661117622e91c705022ca460b8be100560a0c7568081057205d484c8f5f17750c361868a131b5d160e7f48cf689e72fc44848c1a89630a0404a84b108823bd421f8bae89633bd41d9445d9b1e111c5f843b3974e111c64342c3983a255460f423da38e2f3a055c295051a011204acfa508ba0ecc225809508ae20ac3c14095888612c431d864b132a02ac161820108962b4c6cb8acf012902ae2d786e50b060b0c055892d00ee08f4279492d9c7a24461668e38847b184403b812f054a17f471c824b1c7a42fc166823c8c7712c432583b30586112c5b4915f01222e32258c4b10b5e112c488892d22be18ec022815718c124b648884b10b5e115c496890102ae2672496c5af0c9613cc2d782c31c7a0a243b98c6e9057457c496478380822cf2258c4b10bb2112c22b804122be1e0a258c91108ae192c25889008cfb18947034583804616bc161856f0cfa38f4415804289630b0c4c985ae886f03447e943b38b06244409783b3058616bc22590551c7a457c1408295008a10dc132813915c6253488f817509623ba409344378226006c56d813903f210dc12a80eb20c9160e48883b30bb216bc2258457080e457c0a280b9205a160c3bf491180ee16ba473d06302711e2e0a991668767117422b83b30b5e25843c58f7513391e2e16185af0c3f418c1d843b385862de43c585af11ce110c30f83b31b41187e3c588e708863584372861f04fa1a9c5818d9c91cf1e2c22584570886258482788e68f171e2c2d78911076616bc78f8d969223252c2d78911132b0ecc2d7494b8b5e01dc16180ab1ac208f40a890a300891e2e203894b01721e2c2d78fb323511e2e3c585ae9327428c09c494b88ae252c47382c320161dcc646494b88ae252c80589009297115c203842703560b0c055845720161dcc0608c610c4614cc4a549858fd23fd24a5c457109218a44a54983a1362fca4bdc6290c0d23e621780c5109116be83785ae91170a944aa4795892640aa2d7c0ab111616bc3ca8407017227748848bf491173ff42d78795080e02e4055888b13ba4424615488b91f216be2d785d90156115c0208ffd174116be3ca84570156110c2d7479581561e544bd8ffd17e5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a45dd828100061df208dc0e11c8a032204cc11b00060262070c443000e03840b3876316b9059e070816706d6314c0118d4f1a6e43842608cee86d703840b380231a9e0dac4c68d37089a413c677436b81c2059c0118d4f000e19546af416781c23c7c0b38f99173d059e88c80e100463c7c5ef80070caa2f92070c00702ce126c0708e4516d103868168167093603841b5908f1c8a3654260ca8d1f3d0dae0b3849b09820dac4d344c19c8a364a24dcf1f02cd0db6430870d10c509a6281841c82cf0384003826916560db45d48021211e308c0b38f9e86db09a4070849b06da1464134898289372634611436d84d230841b5c0070caa0382134d1190a4a038424d84c1000e00dc134824d06d62fd42c481ff0ef6107413e871f09261c3425b426981c2126c1b684c1000e09a44c68bf7185209b4218877b124618942a08c3084d3001c062803704d209345fa8bc923261a3a134c007018a1e3c681803704d21fc43f984310a921624280888684d3001c062826d04d20ce42c48887083a140c5e98549239d0db688c836c890303142a587f286db126c070800709820944240865517ea30b41b686291721130624d80e1000e13044c68b2e8983038424d80070982195459644c1800e2554591449b81c2001c05f849b098637145d68ba10b12221c2ab8bab0dd213022abc44d0c65130e2c9825104da423c5d086230ff218a4260c9891761126e0038dc5163504ce0a186e281c303840998023129504ce78f80e19222001c0118c0d2232303c0118b2717de3dfc00f82b90bb6028a003c4470886001c09980e11c8a1af2099c00701c2032678f8d88800f03842ec80230266001c5f0900d1836305c0a48ae90191001e22180e1000e126c7d98cea89370384003849b09820a147d98e851a3113067d98bce89373ecc67b4133888603840118007181637347d98f911a190386223844302661304003849b01c2130c7d9857d1f2220a2261d00d19de188c5f18fb31d2e2f1a070d00d19de0384261857d0aae3e443608d5e898703845f1859b178d1306011813317be110c6a784c3098232b2261c1330046001c5ef84431a9e0384261449b97b6126c2218cab1a6e13060a08646893703842218ce9180e34da099c44702650db62b189a28267126c1b684c11c8a06ac03b8443026513061b6800709823edc2218e45103d13061b68e45000e3ecc7a2436d8982403424d858f08860db45f98d0b18450db60d5852d06da14b484d868fa0662ed21b6c36d1d45163e260900d000e163c7db844317aa2f244ca8bd08b1f130480680071f662f545e486c117a5130e60380b88983130c72284c10172130c24d802320ea32da261c007098202e424d80231772472c5408c0c89833ecc003449b800e155c24d844309824034261858f0d1e266c611468f9c8a403488c8c288b1f40345fb8f911b29130e26186231c8a43d474b8c208987361c7c891608983126c22180230982391487a8c0e898335fc7c88bee8937001c221855701c2126c3fa8792893720ac5e8446198361a4460f4371983633544c38df2800f110c003414d80ee2f3a003c447118e219c003814d182e41d4668414d918e3e4400388c710ce40cc5dd400790ce001c6aa8c171c8a3622003c8c710ce118480680071f22306a003c8c710ce0534003807717c10536433812f029e0dc40404007800e13ac46380230bb2032673e84c1098614a426b80fb122a0322003c867000e05343928ba6829b231c433849b029a053c60c808102f611542c78096893701dc4638867122503262948f2d22ee293c064849b0d221a3c7f1876a92272ba460c48c7888e219c0038bcf1e3e3462433c44710cd1e4e3c98cf890cf110c433891312e6301c46349a79c8a31824b9c91310ce166c5d4491390ce001c80e8b9c90cf41c42278461201a001c6e28d25209e33e2415d11917a51186003882b088e110c0118c0b08c23432415c447004620ac6278ba51c8a3172415c00712251e6678f8da688c33e446e643bfa1ea360214fce3d17f9001e2238443000d0a3e31085aa800f11840038ba718a232044d98c5e800f0a3c2308799201a001c1df86bd053e391413e8d890a4e3fc47658cb8877f2f8460d8bf1183e158c1278621077d001e806886b000e1af414fce451b12362c107c4bf0a22054c26840078d9e0fe44358be118362fc460b8c19049e12fc28884d1025e0a7c43383ad041e2eec1a0800702fa046a147c46101021e64806882b051e445c6aa428f851e391488e8d8890572f8460d882b17e120b612783be8efb20b408d4461888611843be8972932b188c3bd477d8efa11843cc900d1b8a2654677899b9c8a36524cac44f209e117c102886b0a25264e06d83188b1f0aac2c7477d88c21df44b9cf1f118f31847228c528efb371471e877d1a6e0a246a242058c460812230c799201a11844db8993175a2e845d88563049e188c1df446188c21e64435900d118e2eb45d58ba117522556226899a918f40344b9420f8ac638c4107828105ce0eba433c29f1aa111863cc900d10ce231c4aa8cef173e2f8c5ed8beb0c46113c230495593262eb45d08ba317522e6c1278525050613144aa48c78c52265446386e90c0e16044d389b799de2e7c5f18bdb0c4626a622790d4934f25cc5d68ba10ac6093c4d1c6230b5125ce2278dc512e5) (ReplayFast.packedGroup 6 0x3ccc00341bf81ae001c00d81bf00b60c2614d8f32837f035c1848031000e006c0ca8353037e076402a85f91e66017c111841906be3cf43564353800e00c4345859d23a20e04130805f044642d420c835f090622dc3f490a106a604a21c0c00706cf006c799435f80621a2c00d80690832085c079915a86ab006c1fe8f1d22450c2600387730181084e3a187710e75035e0ca85eb000e06542b9904101ae04bc2ce8309078e18e41b7883d02e605c473483730382076c006878f025a17d446083551e660acc850800b06be0df4759830704261274283421386de05cc0ed873706ce05cc0d5880d100e1f64109437d894203d21afc081008a0f64227845f0c460d7a1b7c1d701890c2606b800702e21f9c003819506123f4c11082d5208220f406b8171025e0bc41aa90a106de0bda1bdc5310b1d0dbe209841512520d7a184c309032a1e4c2fa859d0bf60d9e218881b06fa2132184c19501ae1e4c2fa81730b3a0abc46688b11026020421885191085071e40187f1059a212206bc1950bea001c2ce81950ae60c24734883d06e600343c980d7038e0dec41083810ffd071e3dd87b706fa1f2a06bce69010201141b1811f0eae1e2c0938623038e207406b87ae801b00348aa43638f6e1f1c16687b4861306542fa819506de4624003822105aa1e4c2ce82f106ce0c2408f878b03de07941b1848d11810d8e1b184cd0ce91236246873a86cf001c02282af06ce1cec460878b091b1814218892886df1e4c2ce81950bea0dbc0408045091a1e2c31183da891b12343db43738f820ccc2ed436f8d8617ec3de836f0f750abe04080450e9e0abc312866b1072202c16587f8832b234401880070036065441d87bf0cfa17cc1b9817109ba085400b87e78242425a26ec007105623421b9c0310e120bd4320882b042a022410a80310e12137416a868b0ce20fb41b984e5079204a21b9c76306e51efe4688031000e20ec33e870909ba2062384c01b04c20cbc031467d9052234233ac67d0cea1c6c38488748efb3da4040467590da1c1443845fb90023c2440643738e9e0d8c2fd87bd0f96086c1b987ba8bf71d3c1b183098f7a1f2c1bb87b685e3425c00342af810201143a7862510de21b438888388427201c3f3817104fa1df41298b8b05e1065600386292082219c0ca801b00620abc19c825b00c210640749003042601547594213832a219c003801b055e0ce403080310832400c42b86290bfa23343568212855f001c415819590ce18a40ca8e5506721f0418485da832b001c0ca88cb103d06560038867032a0abc76685fb04550abe3148818832b001c43381950d923a4446341958bb220ec3148867032a410446682af0cea1efc21880110d5a106233ac7431e4a21dc33a80da8f7f072409387570f7d065608f81730f8a3c040ca87c70f6a0d9c2d08b6d19fa3fa46ca48679076001c40f88d1003600c44338062841b2124106884491a320ec281c4890a05232e73688c7853608aa462cb6d01f233f240fc629103d22de1eb8e4890b718a482084630a920bf4374857c8a0300ec28042afa24e0aba3dfc4310f7d1e2e3c5885a90ef1cfc3a186eb1a1d20f62ec820b14f23c7c582478b8f160554611483b907620f400387930036219e130885789ba050241fc4e5212d20f640f8793000e20ec3b5c05f0ed642d241dc793106f001c415c01b056920a6003801b0281207e0038819853617f240bc3d722a1204e2878081223622c204fc54908c61ba404f857c8f2f30c478f8e06816f00dc05b909e8f27001c38ac773017d1c4e42b8713146a1c6c4e147138e2a1c4c38689c085e30bc47428df08efb30c47428e068edf237446588d0855f082c5548081073e2c1211dc23b055d1dae30088c08ec721dc3b7883d10751d86345804b03ca1c7c27285970cb11c9605f80371e2e02de30080b680a322b447888ef11e623ac02888c48e3f127420e85ff0a191c2e3b980068a171afc28547018f02151a134c5ff04d11b8e42586f9109d1afe41b8703146a1bfc4e0468b8d1644ba285c50b0e9d1af6137823f118112062a580c5090220d416588068d1f1c2c43b4681906a204c16088068cfb20e441d8701107d140e2188840845f0c040fb85db045d06a688981a90a06229a1b0cd031c2d0c5640c831506c20dcc40b46558e861b9c7b3414183f20a6c118413f959204fc66481411b7913be27780808c8f0c64218803a8bb70c4c2ed826e8c670f5c379857c87af0f5c1e9860c8bb7388c35f459d8536001a2c7cc1f1e3e37c2277d18f09de305a2c6c6e90a821d02073c0e7146628bc38289be8afb181c208850c8aaf10c420c436382a20554613435d86ba253c340898f06c626821afc07706bd14c603b8c2d2232309a290c8dd116e0ddc468410d92a604343b0859d0e1a2742285c50b0a4226641b789c28a430df41bb898a8a1725244b6837312a10f666378f1f17450d761ec835d129d140688984c39f961062260c5210f2d001e2238006893710c420b436b9b4e446445842519b8a2cda08dc53104f903860c786f30a15010e102867d1b29001e221800701c21af2003c0e1125a0384003811b1652010c5d380211efe2fc208dc4430235010e4c6804282cf1634303404388860384003811b1652305c60d856304a200fc5d3803705723aa40538adf018a05d40c08c6d0086)) (q (ReplayFast.packedGroup 6 0x384073819307220df41eb86f30a190e46820800709fa1274232860d21420f342cb4193800e01348318007009a0a9417685f503260ebc223816a832701342fa8007054a0bb41d783a90bd615cc07080e703f621ac0ad81d503861a5c218833f0912064c28684191c8e0044242419389fa1fa4303841504450386073804d000e0e4444580e1032609a60cc840307923cf20ccc3330f05064e0708391000e0134223883d01ce3b4c15281930bde0f9c1348f3d03320f3c1f6c16b07590f9e18182ff05da403c22c86010bfe2b7c28482dba21e067a0c9c44701c20314003804d054a0e4444583ef107a039c76981fb0bfa1b4c3638659093a036c28383d707ce176c18c819301ca0b6a1f3c0e71da6001c0268447107a0e4415285fd0da607ec3638659093a0f9a070c007009a0a941c8888b07de111c41e80e71da603842f783ed017e024413483f5082509a67e584650a0e09a428244658946191a209c1ab000e0a941ac85d906361e0c1768491201e09a42188057109a2114331883287df397c726822a87db03343018ade81c3001c0268391088e20f40738ed3054a07ec2fe86d30d8e196424e80db0a0e03840c4831907cf0bb4807855685b704c40b582da87b30bb410c82271f050e46026800701ce111c41e83891da61bbc850849d1182181424d43899da6141424e8826870324bc1bec43109850dee1c4909686f304c43e1404384fa010c311859b1a5d0d8e29185151a310b0e42688430e2e20ca091c537154a147c69140e7800e013415281230d8e17d42f786cf01ce0e5c39b822b114e0ccc13740e7800e013409186cf0c96048c02686cf0a8e039a112cf9b09b21212073c007009a0a9409186d30bea1b3c0df85ef088e039c062867504fa035c4308835059e201a0dfce5f1d0e08aa073c04d024617bc0038447107a1b3c2fa82a5044a39cc184822b074642fc74f80e704fa06fc45688ed059a22ea112c04d024617bc0038447114e1b3c2fa87831cb639540ca81ef025e3a7c073837a832b001c22387148247001c026819507de048c00383ed024618a42a38123000e0134152804b032a0bb418486291cbe111c03f827d044a001c02682a5024618a40ca8e5f00960bb418485eb1e9a1a2c22382c30e2a0d8a1b6c969137a0b2c49c42df879e454203fc7fb0d7e01fc16f86d905961c0c38789d286c746ac0f742c3809604bc161872513a90b0e05f868f06f507863f98835100e21941038862832b048c2f58007009a0a94115819506661af20cac007024617ac02682a5045618a41d783a907a20654161854a832b048c02580070bd60134152822b0c520ea41e88309075e111c0ca81e086131f04189826f1c4608fc30742c3809a056c09186291c9a17ac3088447000e0a942ec850f016e07643b18465058633646fb8fad1911065602681230bd6111c00382a5075e08ac0ad877303290b7e16f85150a56362a0cac0bf1581048e003804d02460fbc0ca42df9b26147c6c44195800e013415285fd0246089c10c822105da0b7c8208447032a0d4c18442e58a960b921a9c6e70dd642847e5801701a2120c4c94309809a001c15284470bfa048c1768221032a0f4472f83ad025e151c172c37b1d3e1c4a0cad041114e18340ca91c30a96397c4e6827d044b163c2608480832b0654875873a832b0b7c72f810d032a04bc32283ad0b1e0f3418c90b1114a4464672420986f606fe32288a51e3e2f12091c007009a0a94223883d02460dcc3e085db075e0ea419d812f032a0f440f0874303b2140a0cac73b05c9048e0038447107a013415285fd208207ec006819504120f1c09181bf07ee1b9c850843104490b6e3cf83630f921ed43e385a5118908967e5803b0a020c64083837c837f0b6c2a5840307221cdc19a864f0af622ca091c209088e0654003804d054a17f42b981230a920fdc15285fd0ae61a7439c4123818a152c183812306f6035c0df890c8413111c0ca8007009a0a941d781e1a0c605aa0cac007009a0a940068447107a17f42b98359032a0fc41fa83f90d32192c82088a7063208240e781e10e010826218820882470894091420989123a7c4c8892313e625744f789ed13e21bec10441958862013400382a5075e17f42b983590bb2065418488c11e6618147fb430983561cfc39d81d90d3a0c6c426884f1066206c3328766832b0134003844703290b96086837a832b151c15283af025e06542fe4225844a21c437e886e844b1c643838874837f218443185a50fe5065674f86970e260dea091c36d10c90136223804c823f39940a040d789820f9c690404d832a17ac0ca80070ae6035c0df80310d16013473483c706aa047c0808123043e47448ad4123803600c403380310d16199c2fc908c823f001c018801b0d16018c10f821723a2456c07581710eae29c2026c19501ae06fc026811e81ab101401885c300c501361728101000e006c0188123042e018420c804d0906089406a4123800e15cc018812305ea006c18442e5800e00c4091801b0d16018c12d821f042e47441a9817101d6088c2fa831905ca04843784353803607941eb80ef22b5047e0df8173023e29c2112c0310d160de20dfc0d7032a06fc00380310ae60bd4181822504323f4c1a980310d16001c1bcc37905c90d4e06a864f011106fe06b8007003606540df876b0bda) (ReplayFast.packedGroup 6 0x13b401887831f36111c0c980310d1603040ce8fdb06321e04251858a80a30384003804d0086222c05b803d0a96035c031805107d62302028c19911161f8c0cc888b054a08041158f9b1cbe39b41c28395088e17f40958e8b02620142031c007009a010c44580e101ae152c05b810100fe0c3c031809f10c6039403084b3094e11fc42840e5800e0134021888b01c2035c2a580b700fe018c421809f80be016c85a809f0bde00c40038817088e3f3204fc007054a17f4300800700360a940cd80310d16111c060839303220b7c1f6406380fe0bfc18780e1016e00c4003801b013e0424031409f800e013403f804305fe0c3c080888b01c202dc0728489013d0396003801b05fe0c3c01880e5021201a2072c0310822111c7ee80c080ff0404003804d0086222c07080d70a9602dc00d82a5033600c434581fb00fe456c0729145083a039c36986c70cb2034417b40e78bfa040c300868104f90396003801b054a066c018868b22b609840fd805f216a106428084a106fa1804223839280ff0404003804d0086222c07080d70a9602dc00d82a5033613b4018868b0f0608ac7cd831900fe111c03180e501d2107407383a3024e0de2073c10304fa07841b6407f800e013415280b7008613b4018868b0036066c3c1831900fe03a42c5407f800e02dc021804d00360a940cd848909da00c434587830632040444580e10a96227c0218007009a0a9411581011116038406b854b016e006c0cd80310d1607ec07884a106fa290436384470726180c03f86af0f2e0e341a8813111d5038600380b7003601341528043033613b444580310d1607ec070848907de039c0bc812315ca0c64077818909461e0420c80151f360344396823106fa39b41ca876082471bcc0c781210cb2127428641218d8e0d2c2cb40ef80360a940cd84ed00621a2c0fd8ae5063206242518781083200547cd80d10462017c32c81e50d8e0e42070c007009a02dc021801b054a066c276888b00621a2c070812307e22b948ad8547024200c400d8215072a03cc077841900be079a091c007009a010c4458547024505e617786d30cf5048e003804d016e00c4345804301c2048c152815b02f208543388349030604a20bcc15b00360a940cd8231074e00541a4812702fe456a091c10101c2001c05b801b0062048410a80170fd210640308489113d048600380b70036010c0a041038bfa17fc35f4101816e001c00d804d0086222c071ce5f0281038600380b7003601340218eb881af035c0918363235e346a06ac40702f2311204fc54b0212227a032c0d104650166018868b00762b940344043800e15cc05b80310d16006c02685eb0bea3ac402180e100b2118c2a686e9114e019434e8213078e038c1af81f910b5019602180b701c2001c02685eb0bea006c0188eb100b215343748573054a0c0c17f82ed07ee084c06a833d06be15f404f82da80b315cc018868b00360a940fd886b0d2e039c08083c700b2078c0e7806500c615f4111915b0dde2322080c0310d16006c080822104460ea41d781d503860764032857d0c66255c723410180621a2c00d810100ce018c31981c915ca15f427e80da820300c4345801b03b2077c0e683af075a01a42be8fd31c8e18cc27e80d11325039e13082ed07ea040c19f40e1816e010c2fa85eb000e15cc02680e701c21a7408083c71d4e100a080c007003600c475885f5088e15cc34582a503f604840fb8221020107de018801b0327018c08484a320f504862f58447000e030446986ef2142127406d8fdb0a0d04061d783a9091246cc0b58509210e391a073c01b00623ac4345886b01220e2434b86ef2142127406d850715ca0f640c4915b06320fd419f4043809a039c02188730a91010e0038573008602dc34e85eb01ce0f1c00d80311d6217d4345810108061ce41a986e70241040600385730086013434e85eb01ce17d422383f91d3e064a02cc10100b24234572419389120fe40f6827d03262862021c0e7009a0cdc1fb83f51d3e152c2fa85eb088e12240f68043143107b62448a1b1439039e00380b7003600c475885f50bd615cc34580e10d3a039c2a3873b06a61b9c3758121891200540fb90a11fa20c62073c007009a02dc01885f5088e0a940f680e70442088c1d483af024205aa073c1ed000e15cc070804d0d3a17ac2fa87431d3e1c4c22382a504fa039c021c0430b1d07b6003857301c2013405b869d0bd617d43a18e9f0e26111c018827d044a088c3568419083a017c03088b703d9089615280e70327163c311879681cf26fc4b582cb12750386026800704aa02de003804d0326222c07080e7033202da073c007009a064c44580e1060a02de2a6800703f601341528193088e20f407380e1044a0df42f7888b016e10c405f803b105e09bc1c0822b1e9a128c27f82ef02161d8432c8391871a165a1bed0410bfa1b4c2334225854a127406d826f04490c16003804d0326222c070854d000e013415282ed060a17bc1d48ecf0326403c44583ef01c2039c0fd81d9038610c4244871f083619ec72386010ec609f4402883305822042182c193000e013415282ed201e0c14223883d01ce07ec2fe86d30d8e196424e85568327038407384470bd617d441e904103260f1c1f3839106f90f9e02680e107ea0fdc2a641938bd64104223883d0bea))) (q (q (ReplayFast.packedGroup 6 0x274050806b8036098410b88b522b501a6003809d0036013431490410bfa010c18684470886019c060802b00d2084c00385730809019e00d806700d60c92050c007013a006c0268629208217f402180870dce42841868f3304320bb4192801701a20c6415988c0813f01dc5f7409d8086013431485fd010e001c22180230856039404e872906e6040204ec09d0086013431485fd0886001c2158447013e088404e80230086013431485fd0886001c072842b010e111c08082d5013f010c00380230ee6027a04ec0230086013431485fd088603942158087088e0274394837307f2031418f409d809a18a4021842b088e008c04e80c51066212440182cf014102760118043009a18a42fe8007088e027411080e6820324a430288c0813b013401180430c5217f422180e50856021c37384470202001c17685fd208242844608605064202fc04e84370561040600380230086111c073c3af025e056c3b98077181e2c9c5d28f7917710136221804c814335f41df8cf480af18843128dd0809b111c003877300ae013400380e70c960282074c59504750286003801b014220fc0a040a18046010c003801b01e602843b140e7800e192c01180070086013402b80c101e6006c07381e3056a017c0a08e5f0255039e02680070036015c05080e68113190431f801b22b607e40a080eb05de0222073c5471d3e1afa050c0e3000d015e02b8007009a006c02180e701d21a1c21380a081d3010c04340e7800e192c011804300ae1a5c0918427016d015e003864b00ad01fe00d8d6700d20cac7b1406397de35fc7c88cf480af010c2138043000e008c34b80630e16015a032cddd182a3e4468b4063854a17b410f806502420434245876480af030400380430d2e008c03f822100ae078c74f80e701e5015e074806302061b0c02b81d90edd03a61d781d900ae03ca03fc0230086001c060807f009a1a5c00d80e90202075c0e581e303ba0cac27288fb00d2359c096802d048a0fc415f810309de217428f80e68207305417c81028203010c34b802301e6151c02b40f39bba3c7c60a40e9803608a4009806903ba07441d78100810f17ac1ad40659baa379c6f186c104f901362218043085601341e882f0809b021c02680e9000e019422380430046063c079819183220ccc195822a8323020c184840306c21a244fa8afc831f02dc091cdd51bce09f48708c7e810f013400380e900ca111c0218023017e03140e58123079604fc14082a5010e3c0c08189f9024104fe1e586870bfa180c053803506663d32091c04d000e111c06281e301d2010c011812305020a94081812b9d3e039a091c04d000e019422380c5039602fc07485fd024639441158f4d06560af41ff4123818a072c05f80070086008c0cc83091e9a029c30089f501c3304478f8dd8809b03a40038065088e010c01185d9032a03841e8804d01460a04152884d109620cc38881028147340c2fe86030146403c73c8f4c81c3065400380e9088e010c01180e101e70a0415280b702050386011804300ca03840ca80e902460654079800682470454426884b016e20cc4018207128504866088dd91bbe3c646d54115865a0c22081cddd182a44743a741018a8e3a7c28540e9808610bc72f800700ca111c0218023032a04041e880e905020a943ac8315053d04060ca800700ca010c10085d902020cdc183865b0c860fbc1528e51091604542c888451286204411a854f108d04060ca80071cbe03ce10085d901df213440d884f10661a8437f82e281d3397c0df822b0c821f0437a40e193f626bc07086ff13f90196223806480af015c0738703217101962f58064816f1b8c426404d809a06ac05b40e793e627c437c89ee81c337546ee91191bc501fe57a8af922322bea032c02300860394032842b01ae0c341ad83d10dea193c2fc807f06e61d940708d0281cb37446ec91191bbd038621580d7018a0dbc0f191391d8a08243c681ed0a36375a03fc043061a0d6c37a864f07a2410401180070856019406b85730ada01fc681859101c20abc1ae889b044216646088f751b0503861d483ad05da04bc1b082e480ff10ac06b80c501c2086411380e500c6226c03f80e71d22076444740e7a27214842778205027d03961d68ec503a20764252889e81c30ea41ae806281af02fc426884b10921c346ea8de70c4609f2032c0071cbe19ac77c80650bda001c2b9869906360c1c72f80430856008c2ec8773017e027c4268833103602dc1ac83a90cca06ac1e88767109d01962fc8064813f02fc42688330e3a018a032c0070ae60c1c72f804300460d6c1e88065013d02de2a580d71085027e1d4806280ff03cc25640659cbe0c1c1ae406386d60202021c0070086018c1508589110e1aa43138daf208215bc0fd806506161ba412e85cd1f3a19a47e7859f0cb1019631385891b5e221c820856f1f3e07ec7fc85af06621c9c15d865504c6097425088aa80c7010c313800700a30a6c844404d817e2094419884d1422212a021c443000e013405b804311160384028854d04d2001c445854d00360a940cd80310d1607ec03186f30242019432c849d0a09019615282ef0da60ea41e7850880c7001c445854d00c6098400d82a5033613b4018868b03f60c64251830b00fe1b4c36380650cb101fe51585fc80c7001c00d82a50336) (ReplayFast.packedGroup 6 0x12601a8627000e15bc01180431116110c22380bf0092015c325867480af37546ee8dc518fd012601a8627000e237c2b7888b00ae16ec02440578c4e2162024c0350c4e001c2b782a511be08ac1c79096806b001c0118043009218a42ec804d006a1b34367806506461ccc02b842700c6111c03380bf041a210c6e885251bb1015e02485d90046010c026803500ca1c9c3678629000e3d54820835b0c0e090c02b801b02da1fdc1fe4057808601242ec8023009a00d403287270c520d6c22383230d9a10ac02b80e080cf01a441b4065800e17640118043009a00d402486290d9e01940338069803607e414d88c10eb60adc075904122b5019e00387730bb2008c021804d006a0124314806500ce018c22380bf085620cc424820d1b0630441678e3c80cf1f04189872106763a4c711823f0c11019600380631056008c0218049000e18a403184470ee60192024c44708861c2c024405786e627e2024c0490bb2008c021804d006a001c034801b0bea01ac12d805700ce25e44da8649023d01ae2fa882a80d3008c02185d9009a00d40248323085602fc091884b0bea211403487f10bde0dca034c5a31ba2360c63d88951bb1019e1cb814080af0ccc0a08397078e0ffa024c4470886001c3b985d90046010c02680350bde010c2138063000e010c0358067003605042ec8023009a00d4034807f00ae001c10a86732082008c021801b0bb20134060804915da005c54c85070a1a0e8431d407f9cbe396c6a4406b80c617640118043009a00d4003877300d5015e02b883280d717bc21580bf1066019472d805790962124106805680d3111c22180070ee617640118043009a00d40348063000e01ac00d807f212e12bc0a0407f8bb2008c021804d006a01fc0038069042a0e8203fc5d90046010c0268035000e01a4035801b00c60502035ce5b08561f0405f8ff9109620cc42787051baa2e041db8c7e80d3001c031876d00cf001c3b9800700c617640118043009a00d403385f1105610ac05f87f1013e20ca033c0070ee6001c03184470046010c4158065885601a2031c5d90046010c02685f50069015e38d8de6809b082c57940358086001c0268067006a018c026800700ae01940158fb7049210040cc840280cb010c21380070086018c01a801b00ae20640718023088e110c0358401018201940cc84031d160f141e48141072a1f34094813080d7015c01a800700860134031801b103217cc276861101c6008c221806b04c201fc04380b70d0e1bcc5728d7a810f37546ee89a918fd01fe0e581e31daa142404885ff0dde26d4073917302021962035c01b1e9a137c3af4057800e00d4031804d0086021c2fc86870de61bbc850806b06ce01ac00d821904be109c03f4035800e010c21780630d3e01340118447088600d404480570be6028403280c5014602da050c18d027e03340f1819080af001c01a8443008610bc031869f00460dcc4fc85fd054a015a044c035088e010c21780630d3e001c10080230bb2035c05f884b108a063c32f86030bfe20440748846806b110c2238043085e018c34f80230bd600d403280c511f22134386884a806b0224003804d0086021c37786872142018c2f583730de6110c217869f004600d418083f50eca015a01ac18d13aa00d40f1919b05610226003804300c6008c2b9842b060e17ac0504063809a010c003806300cf18a4374835b1031018e003877300c6010c2134063800e03d4011804300ce111c0728063009a110c04480c101de0192044c5f308860984223801b1182050430082b722e6022417a834f02062be478f8a768207039c32c4101891205e2071c01b01c503d600380671056018a077c54d05850396003881900cf010c21380070ee617ac0038063009a010c820835b061a1bbc850844700d60394021830d2082001c03180c10536019a072c007009a4104021835b0dde4284186806301ce111c07240e784c2096c8ad8aed064a2b9424f80d101e90396011804300c6001c02685f920820d6c37790a1061a0d9c03384431cbe0394180876501c1039600d83251ace3f4c0ef81c50906141a04ec0b91a19015e6f38dab1b06376402b86b7140d018e0038773008610ac003809d01ca17ac22380bf108a018c14d880280c7001c0218443109a20cc10080230bb2040407780e70c0606ac40882c100c5040672f81151096180c3888811058209f2073c84d10660ddc40d80ef063a180c40883b507c9039604e80070086008c07284470bfa087410d87c101ae08bc74940e5813a010c011866b0143111c06b409d800e010c011809d088e01a405f8943106617cc04fc8450456200c72f82cb1096168c6c1409d8bd617e4003809d0dca111c021802301ad027622384430086001c0118227013e02743cc8bfc813f111c0218023075e04bc04f80bf038d0136003829b0099027621580bf0fe2213440d837f00ee027c7988c1080d302fc42288330fe221242d082d11b05013602686290086001c2fe9041061a02740508069010e1b9c850806b0ae639a41b34069800e013431485fd2082010c18680870dce428404e806b01ca109c03440e58142001c02686290bfa4104021830d010e1b9c850809d00d6110c01180e506ce0b543a184270036019c3b281df0602359a050c007009a18a42fe904100860c3404386e72142)) (q (ReplayFast.packedGroup 6 0x25c4154901901ce38f460d8be10afe038a028c03f088a010402880d79e1a2e9a028c03f088a0144031c61701e9014601f8543088a012421389ed1e1a302c11e8ae2807f00fc0248051205a37ba028c049205a010401f8049190e11540288d1f02f6035c03190cb012d035e0248041007e321c0288d5b01ae3e2c5c440d78082321c68f85171bd2374c2a4900d1ab637e40878563049e24e442f805f13d5018e68f912d183901460248041007e321c22a805100c6035c5c4802112b1035e25f80b50a223cec09784d0819b158c1278211099e0dfc26840639ab6018c5c480411f16321a031c041190e02d400c90ad010204cc66b815912f90146024803f041e307201fc10d007e01440208049170603cc03180cd1901018e5c18cc51aa900fe0208049007e0404028803f009203cc0318f3905563e8479c82ab08aa2d440bd809680c71574020806300423f247bf8cea80c72d6c5a8828700f605ec040829d229206843e8403f809203cc01f84bf0082144426786bb026a020201fc03f009201440798063019b432c7d040a38d2a1742031c2dd0102452479c8f23168500fe024804100a203cc01f8b391912314412682870ace028c0318589008231442b384bf05ba02040b183f90a22084426782e70d620392051cc5116720934136810f190a185c49f406380822ce48838c76807f0144079803f00c6020402480a3229203345ad8f79195d03360248f8b08aa12fc5a185890a2205f48928606814745240518ab5195d028e2c98071198a035c5bd406385ba012201fc3b304da043c3fe893f0c2e00fc5c34051808203cc02480a300a2320422a80cd1a3205ec0318121010245246688f231e7104860918c810516025c14c823303f20aac47f914304ed018e09180411902033468c817b1aaa159c090900d00c63552091c617201a37b2090cd1901020f74806810f120e35044e340cd816a40346f6812300e6020414580cc80a3028c02080f300920484028813f010204dc09f8081003204b40a082650cee07e412a84f0825b04fc0408617025a145c0bd9149034215244824141827e020468e85172292279c66a413f80f6403468e812b8c2e157c8b14051824204fc09b900d024204fc08787fd0256185c0288ceb229205ec0d0890680a3185c028413f81021aec145807b19d640342b38d1d0c2e17a2051c0410092028c6408de91b99033630b80cc8247048c6f640a381e601240518121013a145c03d80812292279c66541238c2e02da051c049008203cc09180a2826f311428b8135a292279c61c412d9e7245241558fbb0221028e25f8de9188a39f40a78137014504ae08787fd19de347414e9149050e05ec0d088fc824701240798121816a12fc28884d1099e04bc35d906b0e69047e3fe884481e70434079804900823c345d381159bd2302a079c0f3021b012430e904682170d341d540f381e64034079810b021e1ff40868c1b17c2185c05b80e300be27da086c10b00fa38f2085c0f3201a01047868c1b0c2e157c60b87ed0102418c85482ab20a1040e30b80e2820340d462240f381e601240208f0d16522e9c010845513ca38d2079c0f3068d03d67868c1a81e701047868b291e8e2e9a077c28b05ad03a61748d5481cf150c368874a81cb4534305403583060d2401a40e38ac24182070c54302ca0fe43688f2503de1d0c19e810a81af126422884bf0a22443427a84f70bae175437083c305d63d2c3cd8b390eea009468982ad081d034624c8c76814702048a48c3880fb0a1c1468be08093012403e80a31b3a366c352877e817f195c2bb40a380fa012405180be819b0a6440540bf9c1601048708c92816f1ff443440a1816a022621189c880fb0284024807d18c602247cc8b6a814301240518041192602848818b928147028c2228049008218747868ffb1755028e02480b70082012430e917f014502de70080411b8a324a051cffb1915028604a900d1bc1027e0208baa811302548068d8080fb02343bf404980920104641807d1f322e1203ecc83201a3ea46e74049809211146fa8d8b1e1a3062031c10f00a30a1c14e8970809b0a5c40540499bd6362c6fa8df30abe185c8b1808100920d0c83183411cee334a024cdf51be6157c30b8d57021e0a1c7228971053a3062021c2651f9e3e5201ac15b0251008e3b4802304b2018a011c839058a2052003c70b006a001c2238023008601242ec804d0ad6189c2b7805106f607e484b8555053623045bc8f410d56410405f80890e4e1b244bd8659013e098c71185bd07fa05fc858807d03a608c46ac847f1081027e14d8e690455022627289790455021e2948a4e80ff1a5c1f74079887e00d2035c9771dd501a601a8aa2803b007409a406783c6228a032c23903e90126003803516f2012202bc2650036359c1928ae5018201e2024c4430092111c05f8057008600d400388c10c4e15bc03286050852172a032c035110e16f455640578092001c01a856f0c4e010c21485d280a3001c01a862700a1012602480070536015a031c2c7101d015e00380350ade189c84484430d36221c2dd82e1045501260038035088e02fc01180430ad615bc31385d9009a0a9446f8443111641041be804900ae00d40218429000e189c46784470bb2008c026848900c60974379867501e5018e0688fd480af3e7471b82630455) (ReplayFast.packedGroup 6 0xfc7db8115012a04dc6098baf00b23fea09bce3d00ee0a2409c8ecb13390456021803f1f6e187408a8f0d1ff62ec208ac03f00860454786861d1f6e047409190370b0a2e7c80086d71fe9048e04a8ffb174904767fd8ba8822b010c01f8115023a3c7c619411d899212247db85410246047402c80a08247150409183f90a4a3a143bd82cf137104d604a8dc518f9048e890899c822b010c01f8fb7022a09ac6e28bb0823b02546e28ba4822b00fc2a080430c3a132424480a18a4a286202cc62322a5010e01f8059008609f42238541088a362405a80a102c60fe408a81eb22e232e2050c0811b1e11146c486610a82111405a8159030a14240f587270141010e02c844700b2010c05a8019215a11146f88dfd010203de36d80f7073e336207bc4451be2039e0ac80a18912080a021c059016a0064856803f0a82016422280b50032020424480e71bde0a2c08e8043024602846b480e9215e265a021c4451f6e320405a80631b9a33442298025019604ec4a68db501b2037424989d701ee0b9c074889f0b82010a08ecdef1bda185c2af89650e92287a073c541016a0064073848700621a2c800811d0267108c6b4802f216a04b637683f30b761d0208ec081020b041414586bb073e335430b8830820b0e7c66b40e78a82018c04080e70a82018c7db839f18723fcc4a640e7873e332a031c159030a04140934059800e00fc02c827d17e2150403181531b120544040901901ce19b436f902b0271018e02c807717e1016601f8059183e018c08e8883200228545dd411da0020dd2031d0011776018c1fc88cd0d621b440908c1680c7307408e900d1836185c8008081051604b47fa87e90abe08cc031412d8102307460b81710d76238c2bc88f68243131426a411d9f6e2e9c60584530a821ba44704059807e01640a889190101016602c90571bf904560c2810d82b607aa047c185011e041654c850680b300fc2a08ed30dd204140868a431bde354c7fa85b3022a391402c8d5a822b354c0ba8fb7190e2b8c6e9410d821a00fa02cc1890036456c02c84110c0d043614690010ea9042e1469026820b00fc800826b2026335a06bcd530382139c46640498ef23b2201fc007002b00fc00a8049205a363a01fc049002a00fc06b902d088a362206bc049002a00fc06b911919ee01ec04090331101035e0248015007e40b406b41018c2a116a06bc0d7003202d43a3844505ba362207ad0551d3633f2079c615228100fe024902d007e012400a8bf119ee01044428c5e807f005401f80d796ce01047cc8c5e807f005406b827d00922fc41fc804118be0324368816501ce03cc71e8281007e0eba079cde91af9035e024902d01ad039615487fd021e22f206bc01517e203560558e3c819f456c02c40b7826a4342023c1eb03d210140238ae500b607f2028c095209e3792026c0950b0a313a00ac015205a012201fd00d21d500b6133810a802b00fc0248015009a11140208c871a3e05ec22a8c1d130e335c0288d5b005a321c8c3809680a3391460e404d802a00fc02484450082321c60e804d19ae39146ad8e3d0512267479190a8809b307471e8f7505022e544ce402d9eea0202010ce271839005601f80d7007e11140248051002a00b4010828d16523de45dd402d809200fc0288015008200b42ae804d104602dc0b0810501f61e7c0a280e4816f0104411855d005a02046a083dd01f604143d2404d805a05ec07d8a8a805b3e645a84021805a01344c38f7100422ca2026ce3d177500b671e8bce802b012401f8051088a00540208ba71d36311200ac4450029008e30b89f6802b115402087db016e00540d080d5021a1f7c13287cf058e025a00ac0410fb60054097801b02c20204145802d04ca05340bd83dd01ea07e402680eb10460b640d383d30045013613287df0f9e1f5416387451c3a1f4c7ca8275002205a2016c081025e1f6c08a8031029a05ec1ee8233023a07e43ea8f4106a9005600a81a101aa043408087df04ca1f3c16682970fa1005600a828b20c6020200ac015005a033c079804c819f02046a080cf01021f1c41c911507ba2f3a016d0d1010200b4067c61720d2306a016c7c702421f7a00ac015104643ec7ca8011005a3f9a00ac2650036049c0948011002a033c7ca81090e120cd411482750045045608a84270c2e212205bc7db008202dc099812d021904ce097807d0fb601040b08081055203d45e788a119d503d60bd83dd0fa2200441182d8816f02dc07a812da01a37a46058ccb130e027207ac0b7201a02dc03e87db008203d42b3812d026604d64938eda82670aa482d8d41101620242e28186825b434415487b70fa2048688a817b179d02de3ed810f0ffa02dc3e286171a3a051460d41159a3a46646e8410d834203543ef861706e23472080c1a101aa0bec3d940f599d646646a640ef8c2e03ba028c03f00a2035e222804101ad014601f844500a23c34072cf991651014601f844500a23c3460f405180a200fc222804100923c345d3900d088a0452031c10f055225c2028c051007e11140728063088a3c3460d80f52032039c33682550d3903d6222855f14f229ec018854301020a2c41886b1046607e479786ad083a036c2c086050b4e09fc3468ec10e9a05748588eb281cb111403e80e501e7185c71e8c1a81cb1ff4087844500fa)))) (q (q (q (ReplayFast.packedGroup 6 0x93c418837f0209018e0178445000e018c0508445019a2e9c6058bbb221215a2066c445000e01f471e40a182ca3b2c1a6872b055602846438d131ba502867868ba709e6302a03ec07d01c63072016c34d0e561b440168eaa80c700240178445000e184404082a913c60284031862d1c7a307c1dd8be08143001c71e8c1c80c7109c0878e3d1126257a017c02f0056047405a8ea8805f0474223811d00c602d400c8009005e108c6b485b7216900be004811d01ce028405a80190c2242b400e802f01ba325c4ce8c570506149486a84330199037606e8c4d228e10d486a40a180e6039a031c11d088e039c031813700e7431400440638012184408e80b500c601cc0db90d501cd018e08e80b50032039c004861100c6025463e90ad0141018e073813f001100be08e80b5003224044958c8d18a6018c127821105d200ba08ecfb30282039c0048611023a00240a080e7000e4314099414181ce0024308877a827f18444d4413b8c22048a099cf0d120103a67868c7c81cf039c22380e881ef1cbc86340e981ce02d400c80e901ee04cc85680091bde039c30880810d6a0a2c7bd8d5504ca04fa099c0e7016a006485680f70dee039c05a80810db61adc78d40f781ce02d409d8073010204cc6f880f71bf904fe244876d1ed60a642b881bd12cd04ee07380b50032002430881331be237f46ae8287215a15dc040413381d218b400441058ace084206dc0db0d5a3bea074c0e7016a006485680e9003b3dac79c8f3b079a056400e8f7281d3039c00c80b5215a020409981051bde35546f687fd049e03a4108410581ce006405a90ad01020024096813b2002041209dc0090c220204099813b01ba356a09dc0810aee09ec6fa401d8c8219342ba801c82670a0c1458d5a825b001c31b41219cee0d041a1410b800e0102073c0070891038e03e82851ab503763fe91628013001c00440d1926a3e74726869718a9032e2b089748143313c63c8a5118d5018e140828b050e435c626402fa15a31ba004c00900c602844b08dcb005d02860048e13005d023e83290a880c700248ba802e8013018c00c80b5215a018c22280091b1e00bc37b80810db611146c480659512039c65c40638012010462f8d8f005e2fc403180650c2636348068d7d1bd225346c58493011e0a041498d351d96006c1328139197243b4799408f9d0a1d546c4853b20550196004806317e2363c01786f700ca36240b2808f05020a4c69a906304aa006c09c8cb911c6032c3d188f50d2236341328f3305ce0372047c00900ff38f45f8406582a6228469a801b0d663a142ee85e10ab6157c75c82651b19018e004805997e200fe6c78081015641a2004c009003202d48568009088a00fc6f7802f0dee020436d83df02aa1adc244852711ca28740ed89ba807f002405a803f00870064856403f801202d4017861b088a1bdc04086db212500260048c1d1eea020471e82850c3e356a004c00900b200fc017861b051a0104021816500c6019483182971a2222fa032c16500822a5c54a828d0c3631442b388a1228e04e421a84391d960d34868872b0bd242c4641817520ca403428d84f907ea043c37f89c680c731dc03781391d9643448318c8302ea3144068851b160211447bd86f909f5010e64080630912054c0ad88e2807f00240858058801300bc0048f0d0086186c01f8be1052e3ea4605823320c61fa41c586f708c2306c03f8a3b035a289201fc61b0402451c01f8435201a302c0128de91832103429d858116e60c5a021c61b0dee305c24485271432151c7658c1713ce2eea01fcbe10c361bdc2308c1b021e28ec72680e2801300bc30d808107be0a2c35a803f008620c460d81211832023c5dd80cb027602840388025129a3dec24b80090bd217941c1902f0aca0192047d00d0a76023a090c61b1062306c6f480a1a01a302a021c6f70db6305c4e5852714623a043be88f6807f02041458755010200bc30d86b507be0a2c01f86f702ba054402188f711aa077487981e310fe23b425a88f4807f00bc37b803e80c7320461c8d110d66048202cc041174d00fe36d877d007e21ba021c1511072202c43787c702ba0e6a01fc1af11ed00be02c8445016a0064021803f1f6e00bc13e8063192214944f38c3f088e056464c808b0c3a0a04885891d0ace1d3c0398c5880c7010c02c802f04fa111c222844f1b8a457c704402f80b2111c01f854100b202d400c813300c6121c01884231ad2106c345802e80c700fc02c854100c604b42228489008602d47db80a118c230dc2e78692814300fc7db80590a82018c2228043014204de04a8c7881430284292861d13ce30f2099c12d00b2111401f8541016a010c7db8133027e3182099c133026b188c30e8c96826712240508c8f191a157c50f810f00e60a64637828b12c904b601f854100b202d400c8135090e00c43458133026d00be096802e826f016422281370086113c09f8d95127a117a09fc059088a00fc24480b500862154800813f0c2a2d1c660413f968e32fa09bc04300b2111424480b51b8a2154311861d1c0904d60218059088a00fc2a080b51f6e018c09a8a05026d04d6244809510aa187409a8dda826f35fc65b839f15fe04561fc804480b3001c021803f00b204544998bf8822b0164021803f1f6e02544998ba117de03cc7fd40598086) (ReplayFast.packedGroup 6 0x248bf804280e710c4484855f04a6007c77885a88087011c22b8041008640b46494043808e115c0048073120211140238457001201045d7807d008603f47df407d88ae01048009175193101ce22b8041012a00fc0399119192501ce3bd84570082184431281351cde3262034d02d1725015e02b844500122da422b8047008200241284057801201a402b8b2280d300245918457008e01045b78a9f00d22da40398e1304f901ce0048b37089e38f422f80ab0c220382034c00908ae01041284009808e0024034406d88ae04b41ed406984fa384c22b8f9912c10026039844508ae011c37b807d08ae011c020806901861bdc03981130a72354c7fa86e91da605d407880a1019200242188099016a02fc01d884f1c7a01b41ac86d105020ef442688250bbe0f3c4228319033e0f6489540c99fea354c07886e91d7a39ea05fc4570082026406a80b4814301cc22b8047008201a40618095014210c407e87a6816b115c2c389608133161c5d0400988ae0104004809881433fd46a980f10dd214e431680a111221b440cf83c90e7d028631686e91d762fbc06a8d8480d301cc2228068813302546c290551b0501a637b8457008e01a403ec07d23620052034c457008e0104039811300d2354c800817500fe184422f8433089e2e847be8c3680ff3fd46a985b309c2400446683fb035101a60398457008e2a7c2a180410226406402280690b66354c800862d1da605d403f87311f72026421885010eee0cbc27380f680ff01cc023901900d2354c31686e9008a115c54f854309d2070439e843121d6213438e883280d301cc22b80470a860104089807f0d961b146a98ff50dd23b4c0ba8069013302542c38c5c80ff150c06b84e880e701cc22b8047008201fc67c8f5118c101fe22b80411b8a166c620407380fe144c03f8073012a35fc8428f9918c101fe03f804700fa405203fc047202a115c219844f12c214943bd84cf0c22186435886bb04fa0454466407d88ae113c226877e80e7115c0038457089101b60878431023d01a624e81670cb1019e24489d880cb025463c85890a6601660369177003e42f202bce9b1699014626484570a5a06ca023c457000d010e0038c3c807f001c63e402f800e3122006c1270252034c0068f9b06a24702016c6bb0ace135421c85e680431bdc3168014803b15842f440059f6600842238021016a010c00240098896410a002c01d201a001401680450042111400e8593001200f4316827d02361b6c0178489143a277c23985b50b8e17245108a23144e24dc1938236805f1ad435b8d96805b008400e8447016a00648568005008a363c2228d89001218b436d80648043001c010801d000a0024308900d012a3fec62e4021804200145f8802d0c3e34d2016c00517e2363c149807e8043001c00280090c22008402380090c2222a40174021800a016200ec007003a00b40108009000a184448d8046803b00b40108005003a11145d08bf70d4a2fe200ec02d000a00240108611007e011c05a801c808f3fec5d0403f805a001402280090c22117c2278c4b12c202fc630402d804200145f88447000a00845f88d8d123601142228d89001218446c7855f0fd900860048005004200b401f812d008e418c8628c61202630da01fc009025a002478f80471b1100b60168005008a002400386111c7a0a54017cffb18cd00b60028007007d00860028021001218440038ffb189622bc4b04021800a0084221875280430324002c10b005a00bc0108005201a0024222813a800b00140178009025a011c0178021005a00140288445001201cc119812d0c22015c800898480af411c5d54051805a00bc22280090042184400381b7012a014482a8c10809b131c0be809880430134016802f088a2e9c016802f088a4034010404d805e00b40028009025a015c2228009025a011c0038c1d01020a2c60d855f0c22178c41884350d620024096804d088a306c5d380671fea354c2088175232201a2033c0470a8601341198031088a02040fc8a7b0036012c3088c1901b61ab420e85810bfe16a42d3824b0d1a1cf41f983fb1d66199c7b080eb1eae019a023c1f90036012c8548255052e180c0234057888a302c5d38445129a124c7fa84f2805b042c00281f9005a025400d802f0012012c003805700fa42a412a82970c06011c096900d01d101f60038e3d00c70a24146899c808f0acc15b81650a861b441fc873d075e1a1433782fd008d015e039802c809b08cc018804b083203b402685b30d590136018868b0036033a016c005005e00b422280091c7a2de413281f90036012c1408289051a24c41168f3301022c3c15b82b30b7e0bb402b402d801204b40258e3d000e150c0fc801b05020a24146893101022c3c15b82b302ca09541fc8ae505fa07a2002cfb3000900866058de922123062002c009005e11140038611000a0084806802d009a38f4142890b21c233ba026cbaf21c230ba016cf0d0b0a3fec5cf4021800a025400380090c2200847fd8c7c804300243088ffb00990016004802f088a001c3088063201a04b408785430142059436883f9005a0084003807d0ffa38f45d38bbb17c2306c12782111c6216a417380050b023dc48a6806918310286004900d000e11143088021055201f43fe80a109c6258a050c08100fa039471e8be11836)) (q (ReplayFast.packedGroup 6 0x3ec2448617235a015c3188855005e276a02bc057185902de09a9035024502860508107011a02f407d87a9087a04ec0a284e30f3d028605b80b50142403421e8e9b01b63fb4353815b02aa0f8c29a8ae31e9e05d4868808081433a6c05b80b5011a10f407d80c10142059c2af91ad02aa3fd429c8d530dd2124c25d868d01ca1cf418887a9035a1eb2072c6170d621b44418828b010102de04680b7017a041c072811301f61ea47a88de9128e0514593813702c9039607d87a9035a1eb407281139d363e6459640e59ea2251c0a28b310abe06fa05bc43d011a030407280b702ee02340d0900d006203ec3d087d7123e438c0d68419034a1f740308fed0f9e168c08940e581ca37a474d80da816f02dc072ce9b024502de0468947028e02dc04040b581ca11140728e9b087a02d20dfcf51165d04ee7cc8164826f107c2fb40e59d3606fc0728441026d039674d81bf01ca110409d40e58a52110407291790d76068a0dfcbf301f614a405a903522f212e45fa86790367124c0d941bd981e1fac60a41b78dd214f4284847b114e3a94210860701e20da20d9c53d1d49035e096900d01ad03964f380e48187030c0838a0082ff05244a3417782ee05fa0d7c635232906a623a888c825314d42948128834f035c8cc8126834b1ec436e87e081bf14a48e24087829203ec294917901be1acc35d81a5010d068e8a4808082bf057c040401d850e00720cfc52922ed0676003802081a3006c068404d88aa01320cdc4511fc1066625e862b000d065667d8de919e9064e67f819185a63a120c7c6a31b3906367658b40830f046c76580e8830710fc003417f82f603ca0bccb271bd22cb20b8cf9901a500260048a5482db002452b41698012296a040c0090101059e0048c1c82cb0024594415d80122f3a0adc009177505560048c1e82a300245c4414d801237d20a0c0091bf904fe0048d1e827700246c741378012362209ac009182d04ce0048dee825b00246f64129801237c2093c0091bd5048e0048c18823f00246fb411d8012346a08dc009170904560048cf68227002466a410580123482080c0091a3103de0048c3881eb002466b40f38012334a076c00919a103ae0048cd881d300245a140e78012332a072c0091971038e0048df281c3002468e40dd801237ea06dc0091815035e0048dcc81ab00245c140d380122d42067c00916cd03360048a58819300245ad40bf801233aa05cc0091aa902d60048bf08143002460d409f8012311204cc009190502560048c8481130024628407f8012320203ec009167101d60048ba680e70024643406d80123222034c00918bd01967cc8b4c80bf158c0d14057a06a309a01fd13b14ed00be02e889c8013115c003803f08ae00bc02f80090082001404a8c7d00ca01d43ed8069011204d477e805680d3115c017803f00be0194722890a80cb015c01784570082017c5d784450b36323a02fd07100af115c004803f000a00bc05c8041189243848068d2c807f00bc01f8457008241c4633403f805e002422b800519fd00be0178f0d007d00be01f802f0012115c020805f00ea019402b806901820222034c09518b9019603284570082017c8ac8c6480af00fc02f88af00ad019601f802f08ae01043f7805fa06e00fc04680750012115c02f8065000a030404484570012001422780f480cb017c227800920aa40343a8803e80bf002404a8457000a41c467a405788ae2492028d00d1a6500b61488155005900fe01f845700a200240028056807f017c22b803f00a20104004900d012a41c463c405f88ae01440048005201a02e2028c457008200fc028859b007e115c02080510aa636543528c6080a3017c8bf805080bf115c00480051a4a1a94623405188ae00240028cf900a2310467e844f02010166487805f12bd015e806897e80871acc8bc403f888a00fc22b80410012015c0218efc80af02545f7861d0245011e5d0828b1745010e30e80f2807f115c0178041001202e45ce900d089e214a017c00908ae0012004c009007e015a004c04300ae00bc2278009008e413c5cb404b8b123e3481d84a6808700bc02b9037008e010c00480688087002404a804716fe3cd45cc917500ad00fe30e8ffb005f00bc023800908ae010401f8445167500fe023845700ae0104004917f167900be023800908ae015c0208b3d1e1a2c6a004c009220600fc023845700120104021802f088a187477e8f0d173900fe004804708ae0104017861d009600fc3bd8072807f00240238457008200bc30e8043007d012e04a877b18f100fe3bd8065188d00be02384570082010c017803f21ea324a01fc457008e00240208043005e03fc299855d007e041c77e87ab0c4a14e464c403f88ae010404a803f005e323c296845700821dec02c85890269010e0048047008601f4025844508ae3c34816809e809701f4021804708ae00240208095088a012c7868ba4809701f4004804708ae010402185b309d618740d58a9f00fe10c41ed806d0076012c37b8d531fea1ba4889884f06360fec41983b90cfe1e7473183e9051645f481e407f88ae011c0048a9f0082010c03e861d0132299c7738bb10c5a01fc42a409980123c34021407d8132011c22b804100fa250204cc04708ae002402080950086187403e8c7900e6162477381ff192101ce0398c8c80fb) (ReplayFast.packedGroup 6 0x11400d8c1317d22fe46178893049e37a4615808f1866392c14740318032011400d803100a6023c0438893087a013c8178581014211a44d240558d663c52027cc110c2e013a029c019008a02ec21e8053084a2ab2029c045003600c421e8893021e015400c8617013a014c81786310b0202860f9860a813b185c6078c0d009e14442a2875c80ab30446f48c2880a737a45f2882d1859013e5ef882d182900c600c8045087a00c4043889317e62fdc00c808f04fa19e42938fab00a500c60228055003710f480684211349005e0228017003600c40274093887a2e32027cb6f087a2e34742807711ce018a018c01b002e01140188f0d009d0246359852705e5013e00c843d16d23a140559013031900c67868b6b087a083c5b4401b802e01140278019003607e4018843d012614fc0478091012f00646c28d9704fa114c01285271fe202a4660408f8176023a049c019003607e4018808d01230ec471e906300c502366c28de91b39013e0228017087a013a045c613106101766bf820f1b01013e24480191e1a017402780878c5e0492027c0190a7e006c0fc803101760164068827d215600640278d7e80bb006400d81f90062017405081f3215101761a28d7e802f011400c81f900ba2cc405d801b0062304c21e80170c5e10946e48125237225146154017808a07e400d8019006210f4609802508a602ec244808d1bd20aac6158f3f0a7e034400b40619bd230aa02ec05d008a10f4595848900c22cbc31780871f522c9a043c62f1646291c522841f21de162471489db007236bc30d825d20ca028c59940619646157c30b87ed164a418c1a18a6d1639017600c8045017601742128ab080bb006402281f9003600c405d805d0912021c045853f00b20344048804f88a6009400bc01b03f2102c249902b113e1a0c4cf8061009e005c0638ee901b20a5c3ab40919822303408c8c14811701546108c290abe185c3f688b120c60d0c5368bbe810f37a4606851105ba279c5fe90631771017621e804480ab2fbc6f48bf4806302ec01884210d16017401d8055010e022c572408f88da0162046cc13003237a4615853f062d022e29f809080cb07e414b90cd011d01167cc8019008a00140a88019000a3c34067404582ca00be0028019803210fc00c8441008a022c03280b7011a02f4017809d005e064400c862f005e3ea45e68589083e015c81d84171ae22102045c045005e022c7a38064811702e458f4065805e0192022c019088200bc04980b70116011404b900d016a06440178bc7179a159c1438de917a616c44ba8bd8816b00bc05f8bc8812f2f547868cfc811700bc0c98bd6808b024c0178019008a02dc04e8425201a064400c862f016a00bc5e6808b012d02760c88bd4808b006c0fc80b7003200bc5e48cfd201a027467a85b104fa149c3598b7d09ae04440ab9063008902de05a802f0f11024e00c80b5005e164c3c480b701ae157c30b91630fea2f2c06d8bc7021e0a1c719805f12ea07c42c08bd90ab242dc3188abd179a1ba404940dba0c60d0c536811081af00bc5eb86511d0902de01780b50f122f2467f80a1016e02fe3518ce8816f418c24740a181564474022409d810e0282045c5b117b2149c359861b140e27b426d89da80a71acc30985e08033006401780b50202001c09f811500a602fc2b3828712ea04140ce81ff0b021624817809c80a700bc0b880b71e720aac0178019201a344c04e4019805e001c09f80e1022a185c05b80b50202157c7a380d30032458c0409149053a044404580d7017e043c02940d7a2920444061ca6d1ed5022e2628007027e022c09784cb09aa134408e86b30a1e3d7c6d28104816f00bc05b815c816b111405a802f087a02da05ccb571e1a2d3205bc007027e3c3408a40b5805e10f40ae40a1805e065204bc02f179a024e6f48bd2805f060c0174087a34e12ac85b405d88422c2202dc6f308e211bc1eb850880af18bc02b40598c6206da02bc41f0b123e348c5847a803b185c00e4053850e093c02c402f805e02340298057091211040614053805e02d402b80530b26110402d813302fe3fb40a6805d01e9016e244900d0882164c07d8fed00b6017407680e70a52052473e80871a2606ec21c82c9228d017602e908b0345017628785290f22035a02dc19d0a9204a444c89d700ba2142029c057005e02d4029844101f604cc294814902fe39f42c18f2d0972053421981410006124c7eb809280a71224220805301f63fb402d80ed0a520524444819f036a16b4075405b81f6016c0968529029222240cf81b50b5a037202dc55f0c2e452404087ed01de3cdc86580b880a7152404b86170abe3fb4050803100b6014c07940a1884e069c29489d680b700c402d4097825a05fc071405b8abe185c0298127229214a48dd88b080af1114017405381f614740bd8455097206e404b8493058a3db2017c0a10912023407d802f017a041c3d4402f816a028401780fb09121124212862f108222344ed805300b6248416382cd05a226044ad89ab066a09cc278402f9d3602d4050802f089203ec244805718462434617852922f2134479684b90d6610cc0018493186214f45c7405781f6015c61285290b0612e40d98c3280af185c02b846b08e2276a02bc84108d22152017c057005e12c46124057984640d4614402f816e))) (q (q (ReplayFast.packedGroup 6 0x360138009005200bc033862f012e023405b80950c36149c4f6400980ce00bc3178027011a00a405b80610012003405180030116400446680b507f22a24054400d8a8a18bc20f8589007640ec00d4009805e0024393800d1d7a028a006c00907f202a43588029016e000c006808b200202d2004c067005e18bc00f8061011e0024051841f0b123af481d8daf0e420112004c067005e151437b862f005202dc0048003002e022a017c09d012a009c0468617005202dc00f855f22c602a48318343068239dc05a40258f2a02d2011c0030115007e011809d012a01cc00f80a300ce060c0468567198a0a1c04c8425005e022c0018024805f019c21e80b712ea025c29e8008804f10fc0334023812a019c0118025887a02da011c02500e6158c2c9806703060234087847108d6008a012c01f014601cc77080990b26019c001808b00b2060c0468025012d007e03980270132019c01780951efe007c877402f80f2043c046802700e600a405b809d00ce02541368025020618c404b4029887a019a013c073004e02740338421216a160404a806700be185c21f808c804f019c2108fc6800701a406380018932114428884bf112e10240cd84f5096e12e426780010006009c01483c30d421974194910d08fa05bc2a8863c8013025c033843d016e18c421f847b011a002405d8095013200bc752808b00b602747c6804a80b7185c12989091dc2394c00f8ef1014500260338097087a02dc0618009206a022a025d1070145002606180670c6211ec21f808d087a02dc03086e900b6229c481809500961a543a083f70152053c004404b811a027430b852913d900be0338631087e023423d8061012a00bc04580cb0dd20274303855f009500be288802e8097185c1298f42805f019c318847b012a10fc046806113da185c04e80cb13ae11fc02584a4801f1acc297861b015e23b41ce8a308013110421e8173088202a435d843d087e030c04a83dd00320024237800f06823a94374805b005e14240788a9911d1032e8528f050dd209c40ff81cb03121e1c1234047808e013a064c0070082001c0a484c900a2017402780f90912041c74d852910f6019c81c815e802b176400a404782160142004c009008d031e0048a68818700245ce40c180122cf205fc009191d02f60048c608173002459b40b780122ea205ac009173502ae00480f6815300245d140a380122e92050c0091675027e0048b34813b00245d6409980122c6a04bc009176102560048ba0811f0024535408d80122eba045c00917550226004809e810f002404c407f8012325203ec009012901d6004808880e700245cf4071801201fa036c00900f901a60048a6480cf002403a40618012299a02ec00900e5015e004806c80a7002403440518012014403a80531e3e01fa029c009000a027c028807500a602040a5836500d1014e004800500a201d404f805320ea03da029c009000a014406080750012058404f806901f605143cf914b0212439419783390f7a1ed41f182c500da1ee4368914c80a30024028844500fd01460048005013e014c040914900a1014e0048005013e001c06f807280a340cc07b404f8012042c03e404d8572114424c8511097e066c27a81750dc2029c307801f1da100b62ec81ab09921b6c20083e11dca00b2022c25d0ba100d67ac816a80630a341498b58805f403405e8056805b3ddc3a7401988021b6c46b400f87ba1aec1c140098306003c004802f1f320542004c009001f1104007400d898a050c26a40099f320064002800f001a03240048445010200b406a4009803200c4002800d019200240078163050e0014275829d030e111406a8489027a22e2006c0190012003c0068005088a03540408489006a0e7c074403582b2400436d8202801b003c00484450032058c151800501aa05b40b484eb091201142b5800d018603a2006c185216200d412e800c808b0064002843111b204f40c340318062006200ac6110c360052004cf99009e0114038802f0236033400480d501d2115425f851102fa10ec2ea85d709ee13e412b87eb09a612541de86b907820132027c019001e0114002811b01aa0b740d14045888a003a018c005019d009614380ca803736bc035401783fe16e42c6400f9f32006c00b800f006200945b04031802e006c0078f0d1b6500967228b6e8037005c007804500322cc40128b27209a05e4229853f205e102c2c0849320562c7421e8b2b003613140ff80551665009600b800f16622c842b38a45008a006421e8b2b003618bc20f90ef0b122c8c01d8e2d00720a1c4ba8b3304f215140ff806b165a1ac412b83d48037005c0078b311642159c0228b2f021e2c8c136828712ea040c3188b32801f011400d800f004a10f40188e451e3e358a018c019011a14fc0478096804b006402280bb087a1084556400f808a006405d801b006200940438425001e3c3442285671a7237a4028400f808a006c0188025003202ec31781f30c161834212808708da2bc412086f5001e09e2012c43d00323c34027853f011e09f40298453004a102c249902b00ba0a4c3aa405d9a6e2df465540539e1a34cc6c1839905261acc045404f9e1a013c6f48d93031e34e2027cf0d00b900c6022843d201a108408787fd00cd006e00c80450062006c609804f010e0182027c0310032) (ReplayFast.packedGroup 6 0xac00b9107184210fc00a801b0066000c04d8bbe8007151401080030031005661580550122131414080291aa22efa008c011179a00348838bd2802310fc0008bd7005e009c5ea8617003e160400a860a801b004401a84eb001900ce02083fb006500260d5803d0012013407f803d0012122401281a9113100f601e8046809b14a428e8c20807b00f40624025807a041a004c0250011008e0118008803f007c729404b80420e9201cc0211ddd007e1298001800e0004010801f0072012600787e48073007c0a28048803f012400380010042007c5e4800f007101267f580070002008400f8077179100e60a281b080030114000401588d200e2000cfa50002003c6bf40018092000402484c9007a001c02580151b01012e26480071dbe004c67d4049800a01247d28d808093012422080068093441c78f8bee800340d467a8ab3155e0002017c41f005d00d6264801280630084022400b8012009c0184007800e00d2001c00b0005006600c8002808b3864001403f807e000a021c9d5000501060418002807728f40014039854e000a01bc879000500d602080028067385c00140319e22000a017d0a7000500b60c580028057340c00140298952000a013c2b9000500960588002804700ac00140218166000a00fc0ad0005007601b8002802f000c01f91071505004e2208012802b002407e8013000a041c2448003015a1ea2009c013000a00440b5813114e1004e0018005002204c40b580b1020e002407e848910f5004600182b90006004c21e8197000a029c0528f65002202b48de91be8027000c0428003000a065c7ad400d801a003e0018183087a0102006c00d024e348c7c0800f1b263c34700400f8006049c0598198801b0014080800d08822f42006c0050f09000e007800d0005003e78f800d0006003c05e8f0d030602fa006c4410019003e21e800d804a000c0138053001a000c0038028801b004c002800f001a015c003805d003e014c010801500fa094c8a4829d0156157c72985810b561a34090807d00a60174028807504da043c143896e8027005c00980aa802f032404440138136007a007c00700ba020400780df0111003e0028081001a015c003805d00a60084095807c801b00340448005010e001c3f5805c801b14bc003804300b90026027843d001202840048013001e000a005c18102190026009801700122cac0c18b311646002c8ab8b21050e013c006803721de2cbc136856112ea2ccc318810f020500360048013002e2cac0068b2d009a2c9a004c01d004600c4037801700120ae402780b3014a060409c4023a2ae002a00ec183002e37fa005c0170306004c0058dff1661002e0098183009e00640058017001a00745968b2b00f62c9200ec0130306013c011801985723b240598e191a0602940c080491d820d5c3178648802f10f4027400f9d0a060c140804501822dbc77a828516c1003600980470076003421e8b2a801b00140058047001e14f4294803b005e13240098003001a012a007c005001600ec01784c900262c8c01c818316660f8c359800f02e60062007c039002600ec59986b31646001400583e3002e14a4023801d001e11dc23c89ad073a27c2007c01d0072004c01d8b330d662c8c30d800500160f8c00b802f008e003c23a89b1073a281a00ec039002600ec5998b23000a002c00b8529005e011c00e846f001d007623b847911b5005e002800b007600bc0098b230072011c00b801d166600b430d80330c5e1f1a019c01300762c8c01c861b000a002c1f18047006618bc41c4033802600ec2648003000a0e1c01a401d802e004c01d8003006600140058529008e14f40d7841f10a239ec7524017802600ec0018005001614a401784c9164600e40238b2f0c2e005c599853d10c2007443286bb164a245c025401d800600143918a730095005e009803b164600e45978003000a002c37b86b3005a007400b404b82d6041c07d887c807700e401d8045851a02e414990d316b100ee00290e7001500e60c180050016004c59880471f22024a017c0050292002a011ce9b0015007e028806c800b007c0028003004601da002c4410009008e0a98022800b001400f806d004600bc04d80aa805f007c011900100ae149c00f8023000e017476591bb010100a6786805c804b001c012805c804f11140384023803e008c0388443088a017400180259e1a014a011c01f087a10fc22080bf00063c3405e401f9e4e042a00dc27d003630b4220811e8037006c6b582851d3634ac037807f023e054c09c86531c05006e03f801b05723d2c1e88ec28037047c3178e0d04fa007c701801b1c1e01fc8ab812b0e9d007e21e811e80371dcc03f4017a2ae2c82009c441008d00360cb845c8017002c069809f057200345aa843d16a63aa4052801302ea065c13f81110682005c2208b1e802f13140a98116801b027c15c80d3001638640528b4f02ea10f450b8b528017034c04f80ad11862c7a004c14502a62d4a001c003018600a405b8027011a007c29491c5229e02a483180b48007019c013808d005202dc00f8061011e00bc3178009012e1acc00180a3083e43bc0058039012a186c03286db140d000e0338029016e000c29f80228007009c0468029016e002404b86b300ce00bc00684250132000c293808b099e10cc2628025202d)) (q (ReplayFast.packedGroup 3 0x243d440039d3600060078001000e002c00184410021000e3fa8007009211045e44001800e10fc2208001035600140068c25000630ac01185110076279c5e1400d80023c7c6cb8e3d0daa018c8318db719bd00060d5800b00021104001400180163c340004003802200040068021008a000c21e8c0d220e3082001c03100060064883842d0306005400b801a803310b40c18c13037a005e31880388007008401b8003007e005c00c84bf0a22133c358802f005a00ac3178043087e0c0c60981bd0a8a01aa00cc02f087a303200bc003181e007421e843f083e00ec6108c2b00962efc00d84c500a9000e0108037087a) (ReplayFast.packedGroup 0 0xe003c009800f0002002c24484410006003c0d5802501fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28639 : (runProg 6 (evenMask 217) (s28639,get4 s28639 0) p28639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h74 h85 h88 h98 h102 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s28639 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4802 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,(R Z5780 u36 36),Z883,Z883⟩,⟨(R Z1656 u88 88),Z6986,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u119 Z2839 119),Z7834,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4957 u42 42),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1095,Z6082,Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z7146,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z596,(R Z5276 u36 36),Z596,Z596⟩,⟨(R u91 Z1380 91),Z6592,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,(R Z7433 u88 88),Z2418,Z2418⟩,Z3269⟩,⟨⟨Z752,(R (R Z5542 u36 36) u42 42),Z752,Z752⟩,⟨Z1520,Z6855,Z1520,Z1520⟩,⟨Z2594,(R Z7655 u88 88),Z2594,Z2594⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4836 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,(R Z5805 u42 42),Z924,Z924⟩,⟨Z1851,Z7022,Z1851,Z1851⟩,Z2877⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5043,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u85 Z1131 85),Z6166,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2211,Z7298,Z2211,Z2211⟩,(R u57 Z3106 57)⟩,⟨⟨Z650,(R (R Z5373 u36 36) u42 42),Z650,Z650⟩,⟨(R u27 Z1399 27),Z6717,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2444,Z7467,Z2444,Z2444⟩,Z3291⟩,⟨⟨Z772,Z5661,Z772,Z772⟩,⟨Z1544,(R Z6889 u88 88),Z1544,Z1544⟩,⟨Z2660,(R Z7682 u88 88),Z2660,Z2660⟩,(R Z4734 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4859 u8 8) u36 36) u42 42),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z971 91),Z5871,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u102 (R u101 Z1935 101) 102),(R Z7070 u88 88),(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z403 u88 88),Z5100,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1203,Z6386,Z1203,Z1203⟩,⟨(R u37 Z2281 37),(R Z7340 u88 88),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3182⟩,⟨⟨Z680,Z5415,Z680,Z680⟩,⟨Z1447,(R Z6767 u88 88),Z1447,Z1447⟩,⟨Z2471,Z7513,Z2471,Z2471⟩,Z3315⟩,⟨⟨Z806,Z5735,Z806,Z806⟩,⟨(R u27 Z1571 27),Z6928,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2687,Z7722,Z2687,Z2687⟩,(R (R Z4759 u8 8) u42 42)⟩⟩,⟨⟨⟨Z187,(R Z4885 u8 8),Z187,Z187⟩,⟨Z1029,Z6018,Z1029,Z1029⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),(R Z7112 u88 88),(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z522 27),(R Z5158 u42 42),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6498,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u102 Z2372 102),Z7387,(R u102 Z2372 102),(R u102 Z2372 102)⟩,Z3211⟩,⟨⟨Z707,(R Z5472 u36 36),Z707,Z707⟩,⟨Z1504,Z6803,Z1504,Z1504⟩,⟨Z2554,Z7553,Z2554,Z2554⟩,Z3614⟩,⟨⟨Z822,(R (R Z5760 u36 36) u42 42),Z822,Z822⟩,⟨Z1622,Z6951,Z1622,Z1622⟩,⟨(R (R Z2774 u38 38) u182 182),Z7788,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,(R Z4781 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R Z4807 u8 8),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z898,(R Z5785 u36 36),Z898,Z898⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6991,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨(R u119 (R Z2854 u117 117) 119),Z7841,(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩⟩,⟨⟨(R u102 Z293 102),Z4991,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1109,Z6092,Z1109,Z1109⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7151,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5308,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1384 91),Z6610,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7439,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3273⟩,⟨⟨Z757,(R Z5598 u36 36),Z757,Z757⟩,⟨Z1530,Z6860,Z1530,Z1530⟩,⟨(R u119 Z2626 119),(R Z7661 u88 88),(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4842 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z930,(R Z5816 u42 42),Z930,Z930⟩,⟨(R (R Z1866 u98 98) u108 108),Z7027,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u119 Z2887 119)⟩,⟨⟨Z380,Z5077,Z380,Z380⟩,⟨(R Z1147 u88 88),Z6262,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2220 u108 108),Z7304,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5378 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1404 27),Z6723,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2448 44),Z7478,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3297⟩,⟨⟨Z776,(R Z5677 u42 42),Z776,Z776⟩,⟨Z1548,Z6895,Z1548,Z1548⟩,⟨(R (R Z2670 u36 36) u180 180),Z7700,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,(R (R Z4742 u8 8) u42 42)⟩⟩,⟨⟨⟨Z173,(R (R Z4864 u8 8) u36 36),Z173,Z173⟩,⟨Z985,Z5958,Z985,Z985⟩,⟨(R u102 (R Z1957 u98 98) 102),Z7079,(R u102 (R Z1957 u98 98) 102),(R u102 (R Z1957 u98 98) 102)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5116,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1210,(R Z6452 u88 88),Z1210,Z1210⟩,⟨Z2329,Z7349,Z2329,Z2329⟩,Z3195⟩,⟨⟨(R u10 Z684 10),Z5436,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1476,Z6776,Z1476,Z1476⟩,⟨(R Z2483 u108 108),Z7519,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3508⟩,⟨⟨Z810,Z5747,Z810,Z810⟩,⟨(R u91 Z1585 91),(R Z6934 u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2692,Z7729,Z2692,Z2692⟩,(R Z4765 u8 8)⟩⟩,⟨⟨⟨Z191,(R Z4890 u8 8),Z191,Z191⟩,⟨(R Z1036 u88 88),Z6031,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z2049 102),(R Z7117 u88 88),(R u102 Z2049 102),(R u102 Z2049 102)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z548 91),Z5171,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u10 Z1324 10),Z6504,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2378 u109 109),(R Z7399 u88 88),(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R u119 Z3245 119)⟩,⟨⟨(R Z718 u74 74),Z5488,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1508,(R Z6823 u88 88),Z1508,Z1508⟩,⟨Z2563,Z7558,Z2563,Z2563⟩,Z3620⟩,⟨⟨Z826,(R Z5767 u36 36),Z826,Z826⟩,⟨Z1629,Z6956,Z1629,Z1629⟩,⟨(R (R Z2779 u38 38) u182 182),Z7795,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,(R Z4785 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4816 u8 8) u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z909 u2 2) u146 146),(R Z5789 u42 42),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1799,Z7005,Z1799,Z1799⟩,⟨Z2859,Z7850,Z2859,Z2859⟩⟩,⟨⟨(R (R Z321 u8 8) u135 135),(R Z5014 u36 36),(R (R Z321 u8 8) u135 135),(R (R Z321 u8 8) u135 135)⟩,⟨Z1113,(R Z6122 u88 88),Z1113,Z1113⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7162,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u44 Z3069 44)⟩,⟨⟨Z618,(R Z5330 u36 36),Z618,Z618⟩,⟨(R u91 Z1389 91),Z6626,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2436 44),Z7456,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3277⟩,⟨⟨Z761,(R (R Z5608 u36 36) u42 42),Z761,Z761⟩,⟨Z1534,Z6874,Z1534,Z1534⟩,⟨Z2644,(R Z7666 u88 88),Z2644,Z2644⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4847 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,Z5848,Z934,Z934⟩,⟨(R (R Z1870 u98 98) u108 108),Z7033,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u119 Z2893 119)⟩,⟨⟨Z386,Z5089,Z386,Z386⟩,⟨(R u85 Z1186 85),(R Z6302 u88 88),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2230 44),Z7314,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3158⟩,⟨⟨(R u10 Z672 10),(R Z5383 u42 42),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1424 91),Z6728,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2452 44),(R Z7501 u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3305⟩,⟨⟨Z787,(R Z5713 u36 36),Z787,Z787⟩,⟨Z1553,Z6900,Z1553,Z1553⟩,⟨Z2677,Z7706,Z2677,Z2677⟩,(R Z4748 u8 8)⟩⟩,⟨⟨⟨Z177,(R (R Z4869 u8 8) u42 42),Z177,Z177⟩,⟨Z1005,(R Z5984 u88 88),Z1005,Z1005⟩,⟨(R u37 Z1969 37),Z7087,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z447 65),(R Z5138 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1219,(R Z6470 u88 88),Z1219,Z1219⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z7371,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,Z3200⟩,⟨⟨(R u10 Z688 10),Z5457,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1483,Z6785,Z1483,Z1483⟩,⟨(R u57 Z2499 57),Z7535,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3564⟩,⟨⟨Z814,Z5751,Z814,Z814⟩,⟨(R u91 Z1592 91),Z6940,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2698,Z7772,Z2698,Z2698⟩,(R Z4769 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4900 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1041 u88 88),(R Z6054 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 Z2053 102),Z7123,(R u102 Z2053 102),(R u102 Z2053 102)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z557 91),Z5176,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1354 u74 74),Z6522,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2392,Z7408,Z2392,Z2392⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z722 u74 74),Z5495,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1512,(R Z6828 u88 88),Z1512,Z1512⟩,⟨Z2582,(R Z7635 u88 88),Z2582,Z2582⟩,Z3784⟩,⟨⟨Z830,(R Z5772 u36 36),Z830,Z830⟩,⟨Z1635,(R Z6974 u88 88),Z1635,Z1635⟩,⟨Z2794,Z7807,Z2794,Z2794⟩,(R (R Z4789 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4827 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z918,(R Z5798 u42 42),Z918,Z918⟩,⟨(R (R Z1813 u97 97) u103 103),Z7011,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2873⟩,⟨⟨(R Z326 u135 135),(R Z5022 u42 42),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R u85 Z1127 85),Z6146,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2175 44),Z7171,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3100⟩,⟨⟨(R Z643 u141 141),(R Z5354 u42 42),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u91 Z1393 91),Z6698,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2440 44),Z7462,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3281⟩,⟨⟨Z766,Z5636,Z766,Z766⟩,⟨Z1540,Z6882,Z1540,Z1540⟩,⟨Z2652,(R Z7677 u88 88),Z2652,Z2652⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4855 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z951 27),Z5852,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1885 37),Z7060,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2915 57)⟩,⟨⟨Z394,(R Z5093 u42 42),Z394,Z394⟩,⟨(R u119 (R u85 Z1190 85) 119),Z6338,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R Z7335 u88 88),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,Z3175⟩,⟨⟨(R u10 Z676 10),Z5397,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1428 91),Z6740,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,(R Z7507 u88 88),Z2464,Z2464⟩,Z3311⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z5718 u42 42),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u27 Z1560 27),Z6923,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2681,Z7711,Z2681,Z2681⟩,(R Z4754 u8 8)⟩⟩,⟨⟨⟨Z182,(R (R Z4874 u8 8) u42 42),Z182,Z182⟩,⟨Z1014,Z5999,Z1014,Z1014⟩,⟨Z2019,Z7094,Z2019,Z2019⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z5148 u36 36) u42 42),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6478 u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u102 Z2366 102),Z7376,(R u102 Z2366 102),(R u102 Z2366 102)⟩,Z3207⟩,⟨⟨Z699,Z5463,Z699,Z699⟩,⟨Z1500,(R Z6794 u88 88),Z1500,Z1500⟩,⟨(R (R Z2537 u97 97) u117 117),Z7542,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3572⟩,⟨⟨Z818,(R (R Z5755 u36 36) u42 42),Z818,Z818⟩,⟨Z1606,Z6945,Z1606,Z1606⟩,⟨Z2753,Z7783,Z2753,Z2753⟩,(R Z4776 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z4910,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6070,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z2057,Z7139,Z2057,Z2057⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z576 10),Z5190,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1363 27),Z6580,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2406 u175 175),(R Z7428 u88 88),(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3265⟩,⟨⟨Z728,Z5505,Z728,Z728⟩,⟨Z1516,Z6838,Z1516,Z1516⟩,⟨(R Z2590 u98 98),(R Z7640 u88 88),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3792⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5776 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1648,(R Z6979 u88 88),Z1648,Z1648⟩,⟨(R u102 Z2798 102),Z7812,(R u102 Z2798 102),(R u102 Z2798 102)⟩,(R Z4795 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4803 u8 8) u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z888,(R Z5782 u36 36),Z888,Z888⟩,⟨(R Z1657 u88 88),Z6987,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u119 Z2841 119),Z7836,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z287,Z4980,Z287,Z287⟩,⟨Z1106,Z6084,Z1106,Z1106⟩,⟨(R u121 Z2106 121),Z7147,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z608,(R Z5282 u42 42),Z608,Z608⟩,⟨(R u91 Z1381 91),Z6598,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,Z7435,Z2427,Z2427⟩,Z3270⟩,⟨⟨Z753,(R Z5550 u36 36),Z753,Z753⟩,⟨(R Z1524 u158 158),Z6857,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨(R Z2616 u55 55),(R Z7656 u88 88),(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4838 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z925,(R Z5809 u42 42),Z925,Z925⟩,⟨Z1854,Z7023,Z1854,Z1854⟩,Z2878⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5065,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1138,Z6234,Z1138,Z1138⟩,⟨Z2214,Z7299,Z2214,Z2214⟩,(R u57 Z3112 57)⟩,⟨⟨Z656,(R Z5375 u36 36),Z656,Z656⟩,⟨(R u27 Z1401 27),(R Z6719 u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2445,Z7474,Z2445,Z2445⟩,Z3292⟩,⟨⟨Z773,(R Z5668 u36 36),Z773,Z773⟩,⟨Z1545,Z6890,Z1545,Z1545⟩,⟨Z2662,(R Z7686 u88 88),Z2662,Z2662⟩,(R Z4738 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z4861 u8 8) u36 36),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z977 91),Z5872,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z7073,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z404 u88 88),(R Z5105 u36 36),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1205,Z6390,Z1205,Z1205⟩,⟨(R u37 Z2284 37),(R Z7342 u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3184⟩,⟨⟨Z681,Z5417,Z681,Z681⟩,⟨(R Z1469 u21 21),Z6771,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2477,Z7514,Z2477,Z2477⟩,Z3316⟩,⟨⟨Z807,Z5736,Z807,Z807⟩,⟨(R u27 Z1572 27),Z6929,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2688,Z7724,Z2688,Z2688⟩,(R Z4761 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z4886 u8 8),Z188,Z188⟩,⟨Z1030,Z6026,Z1030,Z1030⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),(R Z7113 u88 88),(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z541 91),(R Z5161 u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6501,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u102 Z2373 102),Z7389,(R u102 Z2373 102),(R u102 Z2373 102)⟩,(R Z3233 u55 55)⟩,⟨⟨Z711,(R Z5475 u42 42),Z711,Z711⟩,⟨Z1505,(R Z6818 u88 88),Z1505,Z1505⟩,⟨(R u34 Z2557 34),Z7554,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3615⟩,⟨⟨Z823,(R Z5761 u36 36),Z823,Z823⟩,⟨Z1626,Z6953,Z1626,Z1626⟩,⟨(R (R Z2776 u38 38) u182 182),Z7790,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,(R Z4782 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4809 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,(R Z5786 u36 36),Z901,Z901⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z7001,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R u119 (R (R Z2855 u103 103) u117 117) 119),Z7843,(R u119 (R (R Z2855 u103 103) u117 117) 119),(R u119 (R (R Z2855 u103 103) u117 117) 119)⟩⟩,⟨⟨(R Z294 u69 69),Z5010,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1110,Z6098,Z1110,Z1110⟩,⟨(R (R Z2166 u74 74) u108 108),Z7158,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5316,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1385 91),Z6614,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2433 u103 103),Z7443,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3274⟩,⟨⟨Z758,Z5601,Z758,Z758⟩,⟨Z1531,Z6869,Z1531,Z1531⟩,⟨(R u119 Z2627 119),(R Z7662 u88 88),(R u119 Z2627 119),(R u119 Z2627 119)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4843 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,Z5824,Z931,Z931⟩,⟨(R Z1867 u98 98),Z7028,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u119 Z2888 119)⟩,⟨⟨Z381,(R Z5078 u36 36),Z381,Z381⟩,⟨Z1148,Z6276,Z1148,Z1148⟩,⟨(R Z2221 u108 108),(R Z7308 u88 88),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5379 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1421 91),Z6725,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,Z7482,Z2449,Z2449⟩,Z3299⟩,⟨⟨Z777,(R (R Z5708 u36 36) u42 42),Z777,Z777⟩,⟨Z1549,Z6896,Z1549,Z1549⟩,⟨(R (R Z2673 u36 36) u180 180),Z7701,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,(R Z4744 u8 8)⟩⟩,⟨⟨⟨Z174,(R (R Z4865 u8 8) u36 36),Z174,Z174⟩,⟨Z989,Z5970,Z989,Z989⟩,⟨(R u37 Z1959 37),(R Z7083 u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5117 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1212,(R Z6458 u88 88),Z1212,Z1212⟩,⟨Z2339,Z7362,Z2339,Z2339⟩,Z3196⟩,⟨⟨Z685,Z5441,Z685,Z685⟩,⟨Z1477,Z6779,Z1477,Z1477⟩,⟨Z2485,Z7521,Z2485,Z2485⟩,Z3512⟩,⟨⟨Z811,Z5748,Z811,Z811⟩,⟨(R u91 Z1586 91),Z6935,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2694,Z7731,Z2694,Z2694⟩,(R Z4766 u8 8)⟩⟩,⟨⟨⟨Z192,(R Z4891 u8 8),Z192,Z192⟩,⟨(R Z1037 u88 88),Z6032,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z2050 102),Z7119,(R u102 Z2050 102),(R u102 Z2050 102)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z550 91),Z5172,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1329,Z6514,Z1329,Z1329⟩,⟨Z2382,Z7403,Z2382,Z2382⟩,(R u119 Z3246 119)⟩,⟨⟨(R Z719 u74 74),Z5490,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1509,(R Z6824 u88 88),Z1509,Z1509⟩,⟨Z2571,Z7560,Z2571,Z2571⟩,Z3718⟩,⟨⟨Z827,(R Z5768 u36 36),Z827,Z827⟩,⟨Z1630,Z6958,Z1630,Z1630⟩,⟨(R u102 Z2791 102),Z7803,(R u102 Z2791 102),(R u102 Z2791 102)⟩,(R Z4786 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4819 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R Z5790 u42 42),Z910,Z910⟩,⟨Z1800,Z7006,Z1800,Z1800⟩,Z2870⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R Z5018 u36 36),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1114,Z6126,Z1114,Z1114⟩,⟨Z2170,Z7164,Z2170,Z2170⟩,Z3074⟩,⟨⟨Z621,Z5341,Z621,Z621⟩,⟨(R u91 Z1390 91),Z6670,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2437,Z7457,Z2437,Z2437⟩,Z3278⟩,⟨⟨Z763,(R Z5616 u36 36),Z763,Z763⟩,⟨Z1537,Z6875,Z1537,Z1537⟩,⟨Z2647,(R Z7673 u88 88),Z2647,Z2647⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4849 u8 8) u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z935,Z5849,Z935,Z935⟩,⟨(R u37 Z1879 37),Z7035,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2896⟩,⟨⟨Z388,Z5090,Z388,Z388⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z6303 u88 88),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u44 Z2233 44),Z7317,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3172⟩,⟨⟨Z673,(R Z5384 u42 42),Z673,Z673⟩,⟨(R u91 Z1425 91),Z6730,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2453 44),(R Z7503 u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3306⟩,⟨⟨Z793,(R Z5714 u36 36),Z793,Z793⟩,⟨(R u27 Z1554 27),Z6917,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2678,Z7707,Z2678,Z2678⟩,(R Z4751 u8 8)⟩⟩,⟨⟨⟨Z178,(R (R Z4870 u8 8) u42 42),Z178,Z178⟩,⟨Z1008,Z5986,Z1008,Z1008⟩,⟨(R u37 Z1971 37),Z7089,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z5142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1224 u8 8) u152 152),(R Z6471 u88 88),(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7372,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3202⟩,⟨⟨(R u10 Z689 10),Z5460,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1489,Z6787,Z1489,Z1489⟩,⟨(R (R Z2511 u33 33) u177 177),Z7536,(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,Z3566⟩,⟨⟨Z815,Z5752,Z815,Z815⟩,⟨(R u91 Z1596 91),Z6941,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2699,Z7773,Z2699,Z2699⟩,(R Z4770 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4901 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1069 85),Z6058,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2054,Z7125,Z2054,Z2054⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z558 91),Z5177,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1355,Z6570,Z1355,Z1355⟩,⟨Z2401,(R Z7423 u88 88),Z2401,Z2401⟩,(R u119 Z3257 119)⟩,⟨⟨(R Z723 u74 74),Z5496,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1513,Z6831,Z1513,Z1513⟩,⟨Z2585,(R Z7637 u88 88),Z2585,Z2585⟩,Z3786⟩,⟨⟨(R u1 Z833 1),(R Z5773 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1642,(R Z6976 u88 88),Z1642,Z1642⟩,⟨(R u102 Z2795 102),Z7808,(R u102 Z2795 102),(R u102 Z2795 102)⟩,(R Z4792 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4828 u8 8) u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,(R Z5799 u42 42),Z920,Z920⟩,⟨(R (R Z1814 u97 97) u103 103),Z7012,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2874⟩,⟨⟨Z331,(R Z5023 u42 42),Z331,Z331⟩,⟨(R u85 Z1128 85),Z6148,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2196,Z7293,Z2196,Z2196⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z644 u141 141),Z5366,(R Z644 u141 141),(R Z644 u141 141)⟩,⟨Z1394,Z6713,Z1394,Z1394⟩,⟨(R u44 Z2441 44),Z7463,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3282⟩,⟨⟨Z768,(R Z5653 u36 36),Z768,Z768⟩,⟨Z1541,Z6885,Z1541,Z1541⟩,⟨Z2654,(R Z7678 u88 88),Z2654,Z2654⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4856 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z954 27),Z5857,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z7062,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,(R u57 Z2923 57)⟩,⟨⟨Z397,Z5095,Z397,Z397⟩,⟨(R u119 Z1193 119),(R Z6354 u88 88),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R Z7337 u88 88),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,Z3178⟩,⟨⟨(R u10 Z677 10),Z5399,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1429 91),Z6742,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2465,(R Z7508 u88 88),Z2465,Z2465⟩,Z3312⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z5723 u42 42),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u27 Z1565 27),Z6924,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2682,Z7718,Z2682,Z2682⟩,(R Z4755 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z4876 u8 8),Z184,Z184⟩,⟨Z1018,Z6000,Z1018,Z1018⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),(R Z7107 u88 88),(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,Z2946⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z5150 u36 36),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6480 u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2367,Z7383,Z2367,Z2367⟩,Z3208⟩,⟨⟨Z700,(R (R Z5464 u36 36) u42 42),Z700,Z700⟩,⟨Z1501,Z6798,Z1501,Z1501⟩,⟨Z2541,Z7543,Z2541,Z2541⟩,Z3579⟩,⟨⟨Z819,(R (R Z5757 u36 36) u42 42),Z819,Z819⟩,⟨Z1614,(R Z6947 u88 88),Z1614,Z1614⟩,⟨Z2755,Z7784,Z2755,Z2755⟩,(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),(R Z4912 u42 42),(R (R (R Z271 u8 8) u38 38) u134 134),(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z6072,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R Z2062 u103 103),Z7141,(R Z2062 u103 103),(R Z2062 u103 103)⟩,Z2998⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5199 u42 42),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1377 27),Z6584,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2407 u175 175),(R Z7429 u88 88),(R Z2407 u175 175),(R Z2407 u175 175)⟩,Z3266⟩,⟨⟨Z733,Z5506,Z733,Z733⟩,⟨Z1517,Z6848,Z1517,Z1517⟩,⟨(R Z2591 u98 98),(R Z7642 u88 88),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3830⟩,⟨⟨(R u65 Z866 65),(R Z5777 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1651,(R Z6981 u88 88),Z1651,Z1651⟩,⟨(R u102 Z2799 102),Z7814,(R u102 Z2799 102),(R u102 Z2799 102)⟩,(R Z4796 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4804 u8 8) u42 42),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z894,(R Z5783 u36 36),Z894,Z894⟩,⟨(R Z1658 u88 88),Z6988,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u119 Z2850 119),Z7837,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4981 u36 36),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1107,Z6086,Z1107,Z1107⟩,⟨(R (R Z2112 u97 97) u109 109),Z7148,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z612 u74 74),Z5294,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1382 91),Z6606,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7436,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3271⟩,⟨⟨Z754,Z5587,Z754,Z754⟩,⟨Z1527,Z6858,Z1527,Z1527⟩,⟨(R Z2620 u55 55),(R Z7657 u88 88),(R Z2620 u55 55),(R Z2620 u55 55)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4839 u8 8) u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,(R Z5811 u42 42),Z927,Z927⟩,⟨Z1863,Z7024,Z1863,Z1863⟩,Z2879⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5066,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1139,(R Z6246 u88 88),Z1139,Z1139⟩,⟨(R Z2217 u108 108),Z7301,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z665 u69 69),(R Z5376 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1402 27),Z6720,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2446 44),Z7475,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3293⟩,⟨⟨Z774,(R Z5669 u36 36),Z774,Z774⟩,⟨Z1546,Z6892,Z1546,Z1546⟩,⟨Z2665,Z7697,Z2665,Z2665⟩,(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4862 u8 8) u36 36),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z979 91),Z5954,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z7074,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z405 u88 88),Z5108,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1206,Z6398,Z1206,Z1206⟩,⟨(R u37 Z2285 37),Z7345,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3187⟩,⟨⟨(R u10 Z682 10),Z5431,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1470,Z6773,Z1470,Z1470⟩,⟨Z2481,Z7516,Z2481,Z2481⟩,Z3339⟩,⟨⟨Z808,Z5737,Z808,Z808⟩,⟨(R u91 Z1580 91),Z6931,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2689,Z7726,Z2689,Z2689⟩,(R Z4762 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z4887 u8 8),Z189,Z189⟩,⟨Z1031,Z6029,Z1031,Z1031⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R Z7114 u88 88),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z544 91),(R Z5163 u42 42),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6502,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,Z7391,Z2374,Z2374⟩,(R Z3236 u55 55)⟩,⟨⟨Z713,(R Z5477 u42 42),Z713,Z713⟩,⟨Z1506,(R Z6820 u88 88),Z1506,Z1506⟩,⟨(R u34 Z2558 34),Z7556,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3616⟩,⟨⟨Z824,(R Z5765 u36 36),Z824,Z824⟩,⟨Z1627,Z6954,Z1627,Z1627⟩,⟨(R (R Z2777 u38 38) u182 182),Z7791,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,(R Z4783 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4811 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z906 u2 2) u146 146),(R Z5787 u36 36),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z7003,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u119 (R (R Z2856 u103 103) u117 117) 119),Z7845,(R u119 (R (R Z2856 u103 103) u117 117) 119),(R u119 (R (R Z2856 u103 103) u117 117) 119)⟩⟩,⟨⟨Z300,(R (R Z5012 u36 36) u42 42),Z300,Z300⟩,⟨Z1111,Z6110,Z1111,Z1111⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7159,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,Z3052⟩,⟨⟨(R Z616 u108 108),(R Z5317 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1387 91),Z6618,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7453,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3275⟩,⟨⟨Z759,Z5602,Z759,Z759⟩,⟨Z1532,Z6871,Z1532,Z1532⟩,⟨(R u119 Z2632 119),(R Z7663 u88 88),(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4845 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,Z5839,Z932,Z932⟩,⟨(R (R Z1868 u98 98) u108 108),Z7030,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u119 Z2890 119)⟩,⟨⟨Z383,Z5081,Z383,Z383⟩,⟨Z1154,Z6294,Z1154,Z1154⟩,⟨Z2222,Z7311,Z2222,Z2222⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5381 u36 36),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1422 91),Z6726,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2450,Z7483,Z2450,Z2450⟩,Z3303⟩,⟨⟨Z780,(R Z5710 u36 36),Z780,Z780⟩,⟨Z1550,Z6897,Z1550,Z1550⟩,⟨Z2674,Z7702,Z2674,Z2674⟩,(R Z4745 u8 8)⟩⟩,⟨⟨⟨Z175,(R (R Z4866 u8 8) u36 36),Z175,Z175⟩,⟨Z1001,Z5974,Z1001,Z1001⟩,⟨(R u37 Z1960 37),Z7084,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5127,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1214,(R Z6462 u88 88),Z1214,Z1214⟩,⟨Z2345,Z7364,Z2345,Z2345⟩,Z3198⟩,⟨⟨Z686,Z5443,Z686,Z686⟩,⟨(R u85 Z1481 85),(R Z6781 u88 88),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2487 u108 108),Z7531,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3515⟩,⟨⟨Z812,Z5749,Z812,Z812⟩,⟨(R u91 Z1590 91),Z6937,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2695,Z7770,Z2695,Z2695⟩,(R Z4767 u8 8)⟩⟩,⟨⟨⟨Z193,(R Z4898 u8 8),Z193,Z193⟩,⟨(R Z1038 u88 88),Z6042,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z2051 102),Z7120,(R u102 Z2051 102),(R u102 Z2051 102)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z554 91),Z5174,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,Z6516,Z1344,Z1344⟩,⟨Z2388,Z7405,Z2388,Z2388⟩,Z3247⟩,⟨⟨(R Z720 u74 74),Z5492,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1510,(R Z6825 u88 88),Z1510,Z1510⟩,⟨Z2574,Z7561,Z2574,Z2574⟩,Z3776⟩,⟨⟨Z828,(R Z5770 u36 36),Z828,Z828⟩,⟨Z1631,(R Z6971 u88 88),Z1631,Z1631⟩,⟨Z2792,Z7804,Z2792,Z2792⟩,(R Z4787 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4822 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R Z5793 u42 42),Z911,Z911⟩,⟨Z1811,Z7008,Z1811,Z1811⟩,Z2871⟩,⟨⟨(R (R Z323 u8 8) u135 135),(R Z5020 u36 36),(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1115,Z6138,Z1115,Z1115⟩,⟨(R u44 Z2171 44),Z7166,(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z3096⟩,⟨⟨(R Z640 u141 141),(R Z5342 u36 36),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u91 Z1391 91),Z6688,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2438,Z7458,Z2438,Z2438⟩,Z3279⟩,⟨⟨Z764,(R Z5619 u42 42),Z764,Z764⟩,⟨Z1538,Z6877,Z1538,Z1538⟩,⟨Z2649,(R Z7674 u88 88),Z2649,Z2649⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4852 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z941 27),Z5850,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z7053,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2902⟩,⟨⟨Z390,Z5091,Z390,Z390⟩,⟨(R u85 Z1188 85),Z6306,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2242 44),(R Z7332 u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3173⟩,⟨⟨Z674,(R Z5387 u42 42),Z674,Z674⟩,⟨(R u91 Z1426 91),Z6733,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2454 44),(R Z7504 u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3308⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z5715 u36 36),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u27 Z1558 27),(R Z6920 u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2679,Z7708,Z2679,Z2679⟩,(R Z4752 u8 8)⟩⟩,⟨⟨⟨Z180,(R (R Z4872 u8 8) u42 42),Z180,Z180⟩,⟨Z1011,Z5997,Z1011,Z1011⟩,⟨(R u37 Z1973 37),Z7091,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z455 u74 74),Z5144,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1225 u8 8) u152 152),(R Z6472 u88 88),(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z7373,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,Z3205⟩,⟨⟨(R u10 Z690 10),Z5461,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u85 Z1493 85),Z6788,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2516 121),Z7540,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3568⟩,⟨⟨Z816,(R (R Z5753 u36 36) u42 42),Z816,Z816⟩,⟨(R u91 Z1597 91),Z6942,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2706 37),Z7775,(R u37 Z2706 37),(R u37 Z2706 37)⟩,(R Z4773 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z4902 u8 8),Z247,Z247⟩,⟨(R u85 Z1070 85),Z6066,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2055,Z7127,Z2055,Z2055⟩,(R u121 Z2980 121)⟩,⟨⟨Z560,Z5187,Z560,Z560⟩,⟨(R Z1356 u74 74),Z6572,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2403 u175 175),(R Z7425 u88 88),(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3260⟩,⟨⟨Z724,Z5497,Z724,Z724⟩,⟨Z1514,Z6834,Z1514,Z1514⟩,⟨(R Z2588 u98 98),(R Z7638 u88 88),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3787⟩,⟨⟨(R Z852 u21 21),(R Z5774 u36 36),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1644,(R Z6977 u88 88),Z1644,Z1644⟩,⟨(R u102 Z2796 102),Z7809,(R u102 Z2796 102),(R u102 Z2796 102)⟩,(R Z4793 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4834 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,(R Z5800 u42 42),Z921,Z921⟩,⟨(R (R Z1817 u97 97) u103 103),Z7013,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2875⟩,⟨⟨Z332,(R Z5025 u42 42),Z332,Z332⟩,⟨(R u85 Z1129 85),Z6154,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2207,(R Z7295 u88 88),Z2207,Z2207⟩,(R Z3102 u108 108)⟩,⟨⟨Z645,Z5370,Z645,Z645⟩,⟨(R u27 Z1395 27),Z6715,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2442 44),Z7464,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3283⟩,⟨⟨Z770,Z5657,Z770,Z770⟩,⟨Z1542,Z6886,Z1542,Z1542⟩,⟨Z2656,(R Z7679 u88 88),Z2656,Z2656⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R Z4857 u8 8),Z141,Z141⟩,⟨(R u91 Z964 91),Z5869,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z7065,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z400 u88 88),Z5096,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u119 Z1194 119),Z6358,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R Z7338 u88 88),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,Z3180⟩,⟨⟨(R u10 Z678 10),Z5401,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1430 91),Z6745,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2469,(R Z7509 u88 88),Z2469,Z2469⟩,Z3313⟩,⟨⟨Z804,Z5732,Z804,Z804⟩,⟨(R u27 Z1566 27),Z6926,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2683,Z7719,Z2683,Z2683⟩,(R Z4757 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z4882 u8 8),Z185,Z185⟩,⟨Z1019,Z6014,Z1019,Z1019⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z7109 u88 88),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z5155 u36 36),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6482 u88 88),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u102 Z2369 102),Z7384,(R u102 Z2369 102),(R u102 Z2369 102)⟩,Z3209⟩,⟨⟨Z701,(R Z5466 u36 36),Z701,Z701⟩,⟨Z1502,Z6800,Z1502,Z1502⟩,⟨(R u34 Z2544 34),Z7545,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3589⟩,⟨⟨Z820,(R (R Z5758 u36 36) u42 42),Z820,Z820⟩,⟨Z1620,Z6948,Z1620,Z1620⟩,⟨Z2762,Z7786,Z2762,Z2762⟩,(R Z4778 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z4914,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6078,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z7142,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5216,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1378 91),Z6588,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,(R Z7430 u88 88),Z2414,Z2414⟩,Z3267⟩,⟨⟨Z739,Z5507,Z739,Z739⟩,⟨Z1518,Z6851,Z1518,Z1518⟩,⟨(R Z2592 u98 98),(R Z7652 u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3835⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5778 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1653 u88 88),Z6983,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2801 u117 117),Z7816,(R Z2801 u117 117),(R Z2801 u117 117)⟩,(R Z4797 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4806 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,(R Z5784 u36 36),Z896,Z896⟩,⟨Z1765,Z6989,Z1765,Z1765⟩,⟨(R u119 (R (R Z2853 u103 103) u117 117) 119),Z7839,(R u119 (R (R Z2853 u103 103) u117 117) 119),(R u119 (R (R Z2853 u103 103) u117 117) 119)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4982 u42 42),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1108,Z6090,Z1108,Z1108⟩,⟨(R (R Z2164 u98 98) u108 108),Z7149,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5299,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1383 91),Z6608,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7438,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3272⟩,⟨⟨Z755,Z5596,Z755,Z755⟩,⟨Z1529,Z6859,Z1529,Z1529⟩,⟨(R u119 Z2621 119),(R Z7659 u88 88),(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4840 u8 8) u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z929,(R Z5814 u42 42),Z929,Z929⟩,⟨(R (R Z1865 u98 98) u108 108),Z7026,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u119 Z2886 119)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5072,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1141,(R Z6248 u88 88),Z1141,Z1141⟩,⟨(R Z2219 u108 108),Z7303,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5377 u36 36),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1403 27),Z6722,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2447 44),Z7476,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3294⟩,⟨⟨Z775,(R Z5671 u36 36),Z775,Z775⟩,⟨Z1547,Z6893,Z1547,Z1547⟩,⟨(R (R Z2668 u36 36) u180 180),Z7699,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,(R (R Z4741 u8 8) u36 36)⟩⟩,⟨⟨⟨Z172,(R (R Z4863 u8 8) u36 36),Z172,Z172⟩,⟨(R u91 Z980 91),Z5956,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7076,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,(R u121 Z2934 121)⟩,⟨⟨Z406,Z5115,Z406,Z406⟩,⟨Z1208,(R Z6450 u88 88),Z1208,Z1208⟩,⟨(R u37 Z2291 37),Z7347,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3193⟩,⟨⟨(R u10 Z683 10),Z5432,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u85 Z1475 85),Z6774,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2482 u108 108),Z7517,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3483⟩,⟨⟨Z809,Z5739,Z809,Z809⟩,⟨(R u91 Z1584 91),Z6932,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2690,Z7727,Z2690,Z2690⟩,(R Z4764 u8 8)⟩⟩,⟨⟨⟨Z190,(R Z4888 u8 8),Z190,Z190⟩,⟨Z1035,Z6030,Z1035,Z1035⟩,⟨(R u102 Z2048 102),(R Z7115 u88 88),(R u102 Z2048 102),(R u102 Z2048 102)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z546 91),Z5165,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,Z6503,Z1307,Z1307⟩,⟨(R u102 Z2375 102),Z7396,(R u102 Z2375 102),(R u102 Z2375 102)⟩,(R u119 Z3239 119)⟩,⟨⟨Z717,(R Z5479 u42 42),Z717,Z717⟩,⟨Z1507,(R Z6821 u88 88),Z1507,Z1507⟩,⟨(R u34 Z2560 34),Z7557,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3619⟩,⟨⟨Z825,(R Z5766 u36 36),Z825,Z825⟩,⟨Z1628,Z6955,Z1628,Z1628⟩,⟨(R (R Z2778 u38 38) u182 182),Z7793,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R Z4784 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4815 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z907 u2 2) u146 146),(R Z5788 u36 36),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R (R Z1791 u33 33) u163 163),Z7004,(R (R Z1791 u33 33) u163 163),(R (R Z1791 u33 33) u163 163)⟩,⟨(R u119 (R (R Z2858 u103 103) u117 117) 119),Z7847,(R u119 (R (R Z2858 u103 103) u117 117) 119),(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩⟩,⟨⟨Z320,(R Z5013 u36 36),Z320,Z320⟩,⟨Z1112,Z6114,Z1112,Z1112⟩,⟨(R (R Z2168 u74 74) u98 98),Z7160,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u44 Z3066 44)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5321,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),Z6620,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z7455,Z2435,Z2435⟩,Z3276⟩,⟨⟨Z760,Z5606,Z760,Z760⟩,⟨Z1533,Z6873,Z1533,Z1533⟩,⟨(R u119 Z2639 119),(R Z7664 u88 88),(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4846 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,Z5847,Z933,Z933⟩,⟨(R Z1869 u108 108),Z7031,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u119 Z2891 119)⟩,⟨⟨Z384,Z5082,Z384,Z384⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z6301 u88 88),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u44 Z2229 44),Z7312,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z671,(R Z5382 u42 42),Z671,Z671⟩,⟨(R u91 Z1423 91),Z6727,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,Z7485,Z2451,Z2451⟩,Z3304⟩,⟨⟨Z783,(R Z5711 u36 36),Z783,Z783⟩,⟨Z1552,Z6898,Z1552,Z1552⟩,⟨Z2676,Z7704,Z2676,Z2676⟩,(R Z4747 u8 8)⟩⟩,⟨⟨⟨Z176,(R (R Z4867 u8 8) u36 36),Z176,Z176⟩,⟨Z1002,(R Z5982 u88 88),Z1002,Z1002⟩,⟨(R u37 Z1962 37),Z7086,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),(R Z5128 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1216,(R Z6469 u88 88),Z1216,Z1216⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z7367,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,Z3199⟩,⟨⟨Z687,Z5452,Z687,Z687⟩,⟨(R u85 Z1482 85),Z6784,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u57 Z2490 57),Z7533,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3543⟩,⟨⟨Z813,Z5750,Z813,Z813⟩,⟨(R u91 Z1591 91),Z6938,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2696,Z7771,Z2696,Z2696⟩,(R Z4768 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4899 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1040 u88 88),Z6046,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z2052 102),Z7122,(R u102 Z2052 102),(R u102 Z2052 102)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z555 91),Z5175,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1351,Z6518,Z1351,Z1351⟩,⟨Z2389,Z7407,Z2389,Z2389⟩,(R u119 Z3251 119)⟩,⟨⟨Z721,Z5494,Z721,Z721⟩,⟨Z1511,(R Z6826 u88 88),Z1511,Z1511⟩,⟨Z2580,(R Z7634 u88 88),Z2580,Z2580⟩,Z3780⟩,⟨⟨Z829,(R Z5771 u36 36),Z829,Z829⟩,⟨Z1632,(R Z6973 u88 88),Z1632,Z1632⟩,⟨(R u102 Z2793 102),Z7805,(R u102 Z2793 102),(R u102 Z2793 102)⟩,(R Z4788 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4826 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z913,(R Z5796 u42 42),Z913,Z913⟩,⟨(R (R Z1812 u97 97) u103 103),Z7010,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2872⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R Z5021 u42 42),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R u85 Z1126 85),Z6140,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2172 44),Z7167,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z642 u141 141),Z5352,(R Z642 u141 141),(R Z642 u141 141)⟩,⟨(R u91 Z1392 91),Z6690,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2439,Z7460,Z2439,Z2439⟩,Z3280⟩,⟨⟨Z765,(R Z5621 u42 42),Z765,Z765⟩,⟨Z1539,Z6878,Z1539,Z1539⟩,⟨Z2651,(R Z7675 u88 88),Z2651,Z2651⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4853 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z945 27),Z5851,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1881 37),(R Z7056 u88 88),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2911 u88 88)⟩,⟨⟨Z392,(R Z5092 u36 36),Z392,Z392⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6308,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R Z7334 u88 88),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,Z3174⟩,⟨⟨Z675,(R Z5388 u42 42),Z675,Z675⟩,⟨(R u91 Z1427 91),(R Z6736 u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,(R Z7506 u88 88),Z2455,Z2455⟩,Z3310⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R Z5716 u36 36),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u27 Z1559 27),Z6921,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2680,Z7709,Z2680,Z2680⟩,(R Z4753 u8 8)⟩⟩,⟨⟨⟨Z181,(R (R Z4873 u8 8) u42 42),Z181,Z181⟩,⟨Z1013,Z5998,Z1013,Z1013⟩,⟨Z2011,Z7092,Z2011,Z2011⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 Z471 10),Z5146,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1227 u8 8) u152 152),(R Z6474 u88 88),(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z7374,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,Z3206⟩,⟨⟨Z691,Z5462,Z691,Z691⟩,⟨Z1496,Z6790,Z1496,Z1496⟩,⟨(R u121 Z2529 121),Z7541,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3570⟩,⟨⟨Z817,(R (R Z5754 u36 36) u42 42),Z817,Z817⟩,⟨(R u91 Z1598 91),Z6943,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2708 37),Z7782,(R u37 Z2708 37),(R u37 Z2708 37)⟩,(R (R Z4775 u8 8) u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R Z4903 u8 8),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6068,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2056,Z7137,Z2056,Z2056⟩,(R u121 Z2981 121)⟩,⟨⟨Z565,Z5188,Z565,Z565⟩,⟨(R Z1357 u74 74),Z6578,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2404 u175 175),(R Z7426 u88 88),(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3264⟩,⟨⟨Z726,Z5504,Z726,Z726⟩,⟨Z1515,Z6836,Z1515,Z1515⟩,⟨Z2589,(R Z7639 u88 88),Z2589,Z2589⟩,Z3789⟩,⟨⟨(R u65 Z859 65),(R Z5775 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1645,(R Z6978 u88 88),Z1645,Z1645⟩,⟨Z2797,Z7811,Z2797,Z2797⟩,(R Z4794 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4835 u8 8),Z88,Z88⟩,⟨Z922,(R Z5803 u42 42),Z922,Z922⟩,⟨Z1850,Z7015,Z1850,Z1850⟩,Z2876⟩,⟨⟨Z334,(R Z5026 u42 42),Z334,Z334⟩,⟨(R u85 Z1130 85),Z6158,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2209,Z7296,Z2209,Z2209⟩,(R Z3103 u108 108)⟩,⟨⟨Z647,Z5372,Z647,Z647⟩,⟨(R u27 Z1398 27),Z6716,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,Z7465,Z2443,Z2443⟩,Z3284⟩,⟨⟨Z771,Z5660,Z771,Z771⟩,⟨Z1543,Z6887,Z1543,Z1543⟩,⟨Z2658,(R Z7681 u88 88),Z2658,Z2658⟩,(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z4858 u8 8),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u91 Z967 91),Z5870,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z7067,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z402 u88 88),Z5098,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1202,Z6370,Z1202,Z1202⟩,⟨(R u37 Z2278 37),(R Z7339 u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3181⟩,⟨⟨Z679,Z5404,Z679,Z679⟩,⟨Z1446,Z6764,Z1446,Z1446⟩,⟨Z2470,(R Z7511 u88 88),Z2470,Z2470⟩,Z3314⟩,⟨⟨Z805,Z5734,Z805,Z805⟩,⟨(R u27 Z1570 27),Z6927,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2685,Z7720,Z2685,Z2685⟩,(R (R Z4758 u8 8) u36 36)⟩⟩,⟨⟨⟨Z186,(R Z4883 u8 8),Z186,Z186⟩,⟨Z1025,Z6016,Z1025,Z1025⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R Z7110 u88 88),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z5156 u36 36),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6490 u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2371,Z7385,Z2371,Z2371⟩,Z3210⟩,⟨⟨Z705,(R Z5467 u36 36),Z705,Z705⟩,⟨Z1503,Z6801,Z1503,Z1503⟩,⟨(R u34 Z2553 34),Z7552,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3596⟩,⟨⟨Z821,(R (R Z5759 u36 36) u42 42),Z821,Z821⟩,⟨Z1621,Z6950,Z1621,Z1621⟩,⟨Z2771,Z7787,Z2771,Z2771⟩,(R Z4780 u8 8)⟩⟩,⟨⟨⟨Z285,Z4917,Z285,Z285⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6080,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u121 Z2093 121),Z7144,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u44 Z583 44),Z5218,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1379 91),Z6590,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2415,(R Z7431 u88 88),Z2415,Z2415⟩,Z3268⟩,⟨⟨Z751,Z5508,Z751,Z751⟩,⟨Z1519,Z6853,Z1519,Z1519⟩,⟨(R Z2593 u98 98),(R Z7654 u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3839⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5779 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1654 u88 88),Z6984,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u119 Z2837 119),Z7833,(R u119 Z2837 119),(R u119 Z2837 119)⟩,(R Z4800 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28639 ok28639)
