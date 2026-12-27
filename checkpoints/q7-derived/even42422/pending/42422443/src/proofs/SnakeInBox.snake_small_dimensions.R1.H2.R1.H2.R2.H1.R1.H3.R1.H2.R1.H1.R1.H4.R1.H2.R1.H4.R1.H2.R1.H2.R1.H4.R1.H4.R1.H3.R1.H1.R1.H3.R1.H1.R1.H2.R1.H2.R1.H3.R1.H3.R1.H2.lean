import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s27765 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 3020201997) (lf 9371846811632964010042) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 8191147079233580695564) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 8781650066171335786528) (lf 1859795) (lf 1859795))) (node (node (lf 1225005489071439884) (lf 783720902490964012) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1466531) (lf 891811142040076302) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861196) (lf 6493974567954688507918) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980599005) (lf 140749300564016) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805747853) (lf 963877535526600768) (lf 10805747853) (lf 10805747853)) (node (lf 2072763) (lf 891811144321777712) (lf 2072763) (lf 2072763)) (node (lf 130307497681061) (lf 9445804900524521013262) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375385) (lf 1071984262045827152) (lf 3375385) (lf 3375385))) (node (node (lf 29140078370853) (lf 1144050657881211000) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1044956071842349148) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 891797393983979546) (lf 16846282987) (lf 16846282987)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 878294296514854936) (lf 4630618117) (lf 4630618117)) (node (lf 15906218125) (lf 9371954905720602493000) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 8560181039900245147660) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 1062939679261229092) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295441557) (lf 1116999921515298860) (lf 14295441557) (lf 14295441557)) (node (lf 1515699) (lf 135799618797588) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 8191093037137563779086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140203773386943) (lf 122052099571780) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52228882915343) (lf 1026930675532202056) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 108863664209988) (lf 4228341807) (lf 4228341807)) (node (lf 108203214755541699262988326) (lf 8117306064141126238228) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408169) (lf 8781713156148537688168) (lf 3408169) (lf 3408169))) (node (node (lf 125906229502117) (lf 7822320299542938452008) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857281687620) (lf 639588118269378572) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16980484269) (lf 90170691190816) (lf 16980484269) (lf 16980484269)) (lf 3539287))) (node (node (node (lf 13356032135) (lf 837756401438113822) (lf 13356032135) (lf 13356032135)) (node (lf 855780697969049742) (lf 12013461584) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609976631495) (lf 8560280119092047478796) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 140748495257636) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 1116999921649516590) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 1112485875721568288) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329681) (lf 9530015758) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238421467232) (lf 1153049056546455620) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 8191210140627843104918) (lf 1135023663659057236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 108863664291910) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 8117459186528457113620) (lf 66527500754985) (lf 66527500754985)) (lf 3522869)) (node (node (lf 15503581351) (lf 8264952087519248678956) (lf 15503581351) (lf 15503581351)) (node (lf 1695883) (lf 6051225687487578062860) (lf 1695883) (lf 1695883)) (node (lf 140203773452463) (lf 891800691847757856) (lf 140203773452463) (lf 140203773452463)) (lf 3359079))) (node (node (node (lf 5301854223) (lf 878300894658461736) (lf 5301854223) (lf 5301854223)) (node (lf 4362477609) (lf 12013633548) (lf 4362477609) (lf 4362477609)) (node (lf 14967087323) (lf 666610815545278478) (lf 14967087323) (lf 14967087323)) (node (lf 8523833435) (lf 108863462883376) (lf 8523833435) (lf 8523833435))) (node (node (lf 50031738740763) (lf 878307492936286266) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524441) (lf 806241101328810020) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 1071934784022380558) (lf 15504023779) (lf 15504023779)) (node (lf 3293443) (lf 8707908146763358076998) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954585) (lf 1144037459983581280) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 129754385449040) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899593) (lf 738675006653104154) (lf 136904835899593) (lf 136904835899593)) (lf 3547567)) (node (node (lf 11879653541) (lf 9371954890327439704108) (lf 11879653541) (lf 11879653541)) (node (lf 6241755149) (lf 6493992581253686394892) (lf 6241755149) (lf 6241755149)) (node (lf 140753327947952) (lf 990879885126402080) (lf 140753327947952) (lf 140753327947952)) (lf 3309935)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 8265096213702441074752) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714383) (lf 9445525676248111906828) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 7305703376888051138596) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 837764098019508268) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 990890333842407438) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103322218709) (lf 87970459942926) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549869) (lf 8560289146082511536176) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832377997) (lf 1026927930309902400) (lf 14832377997) (lf 14832377997)) (node (lf 1581229) (lf 12013928496) (lf 1581229) (lf 1581229)) (node (lf 1099008067021611234) (lf 6493974571253223391252) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3162395) (lf 140752253354076) (lf 3162395) (lf 3162395))) (node (node (lf 55528894275589) (lf 9371846796239801221150) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768226848834) (lf 1044957171353976926) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792429613) (lf 999883785980477466) (lf 68726792429613) (lf 68726792429613)) (lf 3244369))) (node (node (node (lf 1543626759) (lf 900827138058944536) (lf 1543626759) (lf 1543626759)) (node (lf 7449485359) (lf 9150620998433449492552) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879316) (lf 990868890010124300) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549813) (lf 8781541981979301953572) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 878300895061114926) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 1112479278249050138) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 792711604306575374) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 140746078945348) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606352326811) (lf 1135017066589290568) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341871) (lf 16576544836) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526599) (lf 792714903646765076) (lf 131407143526599) (lf 131407143526599)) (lf 3162411)) (node (node (lf 1026919682631049378) (lf 9371846801737359360040) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 876621) (lf 8559928838321111941132) (lf 876621) (lf 876621)) (node (lf 69826438324271) (lf 8707601881097975398432) (lf 69826438324271) (lf 69826438324271)) (lf 3277149))) (node (node (node (lf 13423018118) (lf 1008893187278503966) (lf 13423018118) (lf 13423018118)) (node (lf 8781505959783715618958) (lf 1112473779751305228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 9445732841830971326476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872528070710259515448) (lf 8560289139485441769508) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598996) (lf 878307492533633076) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 1112497970349654048) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313249) (lf 1062927584633323534) (lf 70925010313249) (lf 70925010313249)) (node (lf 17249067257) (lf 999907975236288582) (lf 17249067257) (lf 17249067257))) (node (node (lf 35736342749209) (lf 1026938375871692886) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806492703664705568800) (lf 1112511167039520838) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 57731139051561) (lf 1044916484390387732) (lf 57731139051561) (lf 57731139051561)) (lf 3473719)) (node (node (lf 31339370061861) (lf 9371810775139363586092) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794187) (lf 8781343810401557757964) (lf 1794187) (lf 1794187)) (node (lf 16040960177) (lf 999887084515262496) (lf 16040960177) (lf 16040960177)) (lf 3309929))) (node (node (node (lf 927837191354310794) (lf 900827139132686376) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 106114751783081) (lf 1112510063635562508) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 8559955861018387841038) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 11811815472) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671579283) (lf 1008913531397734458) (lf 10671579283) (lf 10671579283)) (node (lf 4228341787) (lf 98417297195044) (lf 4228341787) (lf 4228341787)) (node (lf 8634112179769926238370) (lf 127552879132686) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 15570108496) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 1117018061242564708) (lf 15101075617) (lf 15101075617)) (node (lf 581699) (lf 14765416540) (lf 581699) (lf 581699)) (node (lf 15638012073) (lf 792718201376342042) (lf 15638012073) (lf 15638012073)) (lf 3260741)) (node (node (lf 12416589993) (lf 9372062976718496792620) (lf 12416589993) (lf 12416589993)) (node (lf 15906480269) (lf 90169349013516) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 120957017227296) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3391859)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 9371954901322555981888) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 990868890010025996) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 8191147092427720228900) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801155093) (lf 900827139401121836) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148056213) (lf 1071955127135223822) (lf 12148056213) (lf 12148056213)) (node (lf 9298167940976811344076) (lf 8781370833098833657870) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 13288128580) (lf 2089087) (lf 2089087))) (node (node (lf 1810581) (lf 1135012668542779456) (lf 1810581) (lf 1810581)) (node (lf 2072757) (lf 999897535378866224) (lf 2072757) (lf 2072757)) (node (lf 1099008066820260004) (lf 8117288049742616723476) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359007) (lf 129757942218856) (lf 3359007) (lf 3359007))) (node (node (lf 95119098552483) (lf 8412490009113151242280) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486430125394151096454) (lf 1112519965414375528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429720636300764741676) (lf 127553684439066) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3375445))) (node (node (node (lf 1171591) (lf 1026927927625547800) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122137102) (lf 9150593983432754987092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134154714497172) (lf 1071933684510752780) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298276040562678857908) (lf 1044925280483409956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893331) (lf 954870335063883822) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 98416626106394) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194702) (lf 8117360104038119899150) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841345) (lf 15838576708) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606352326799) (lf 1144024269602144328) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 120958292295748) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 891794094777991188) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326251)) (node (node (lf 6912548903) (lf 9298167911833444024360) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063703106) (lf 5682263784414951669772) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 13503516619794991923246) (lf 7305703374689027883040) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3277151))) (node (node (node (lf 1155211) (lf 1035935127282958366) (lf 1155211) (lf 1155211)) (node (lf 35737416622125) (lf 806241099718197260) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376104027) (lf 8781713105571002810380) (lf 6376104027) (lf 6376104027)) (node (lf 9445854497302812360888) (lf 96762392510512) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893333) (lf 1008905281906409524) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 990890335050367008) (lf 8120639513) (lf 8120639513)) (node (lf 141302345474209) (lf 108861181181966) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751841) (lf 120959567364166) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 4362346521) (lf 1144031966183538774) (lf 4362346521) (lf 4362346521)) (node (lf 12953575601) (lf 1466448) (lf 12953575601) (lf 12953575601)) (node (lf 136904835916005) (lf 122055723565076) (lf 136904835916005) (lf 136904835916005)) (lf 3440955)) (node (node (lf 89464347826477860678582308) (lf 9150485875051465343020) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436448837) (lf 720652911562194956) (lf 5436448837) (lf 5436448837)) (node (lf 17248919785) (lf 1153009474127560736) (lf 17248919785) (lf 17248919785)) (lf 3260781))) (node (node (node (lf 5435940877) (lf 1008913530189774888) (lf 5435940877) (lf 5435940877)) (node (lf 12953460909) (lf 1071955127001006092) (lf 12953460909) (lf 12953460909)) (node (lf 16846119067) (lf 693632412504244238) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 1062946276331094064) (lf 2072701) (lf 2072701))) (node (node (lf 10805797005) (lf 1116994971498381370) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078618) (lf 1112511164757819428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930430971941) (lf 8191345238716696985614) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244301) (lf 999920069864292432) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 1144039659006836836) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 16577790056) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 8560081968405024210970) (lf 8255283307) (lf 8255283307)) (lf 3211591)) (node (node (lf 3959808045) (lf 9150422825756193669166) (lf 3959808045) (lf 3959808045)) (node (lf 7449747535) (lf 8707601870102859120652) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 130852622024736) (lf 2007251) (lf 2007251)) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 3211649) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 8412670170690432434248) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 1152998479011282956) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 90165322743844) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981059645284720644) (lf 1026915282369413164) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 466967) (lf 806241100255068180) (lf 466967) (lf 466967)) (node (lf 53332690001951) (lf 7305649321597894688782) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457101795695841518534718) (lf 1062958370958917700) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 18144022454295) (lf 954873081494143048) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362592315) (lf 1062947930162167856) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 6493992585651732906004) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227941) (lf 8781650099156684619868) (lf 3227941) (lf 3227941))) (node (node (lf 125906229436579) (lf 8264979106917989695528) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 6051171644292049518604) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484325) (lf 6493992592248802672672) (lf 16980484325) (lf 16980484325)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 1144021517937393688) (lf 10134610055) (lf 10134610055)) (node (lf 131404458762415) (lf 9298276029010826690656) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641470535) (lf 127552744914956) (lf 52232641470535) (lf 52232641470535)) (node (lf 974935) (lf 122056797306916) (lf 974935) (lf 974935))) (node (node (lf 10671546515) (lf 1026916381881040942) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 1112516661644951578) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 8781442890692871716878) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 1062970465587003460) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122606218043535) (lf 1026937276360065108) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 129754385449028) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 1044916484390289428) (lf 66527500755045) (lf 66527500755045)) (lf 3391797)) (node (node (lf 11342766215) (lf 8412499018511429255212) (lf 11342766215) (lf 11342766215)) (node (lf 1679499) (lf 666609716033650700) (lf 1679499) (lf 1679499)) (node (lf 17114718439) (lf 8191147090228696973344) (lf 17114718439) (lf 17114718439)) (lf 3375461))) (node (node (node (lf 1207006484530044932) (lf 1144001176099864606) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4362477615) (lf 1112497969007476748) (lf 4362477615) (lf 4362477615)) (node (lf 6376087579) (lf 6051198666989325418510) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 1044931877553078320) (lf 2056315) (lf 2056315))) (node (node (lf 12416458905) (lf 1035935128759353396) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 1112516662047604768) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668512) (lf 9530114062) (lf 140752589668512) (lf 140752589668512)) (node (lf 141303956119745) (lf 130855172161606) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10805829785) (lf 1117015862219309152) (lf 10805829785) (lf 10805829785)) (node (lf 12953526433) (lf 122057803939920) (lf 12953526433) (lf 12953526433)) (node (lf 136904835915945) (lf 9445777882225291624468) (lf 136904835915945) (lf 136904835915945)) (lf 3440961)) (node (node (lf 11342766245) (lf 8412724198492798189612) (lf 11342766245) (lf 11342766245)) (node (lf 6241755205) (lf 8560009903114404757516) (lf 6241755205) (lf 6241755205)) (node (lf 140753462198504) (lf 8560181050895361425440) (lf 140753462198504) (lf 140753462198504)) (lf 3211631))) (node (node (node (lf 3288604685) (lf 1116999921246863400) (lf 3288604685) (lf 3288604685)) (node (lf 434227) (lf 806234502782550030) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 8191048001141289992206) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619436) (lf 122057602613296) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1269909) (lf 1144021520219095098) (lf 1269909) (lf 1269909)) (node (lf 1532085) (lf 1071955128611618852) (lf 1532085) (lf 1532085)) (node (lf 64328208785445) (lf 9445732842930482954254) (lf 64328208785445) (lf 64328208785445)) (node (lf 3457297) (lf 1153042459476590672) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 1144040762276560998) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 16577839214) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040960235) (lf 10335322138) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 1417261) (lf 8486529190285791756334) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 7305703363693911605260) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 8707854082677108604960) (lf 2023603) (lf 2023603)) (lf 3449251))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 7315234853) (lf 8265096210403906191418) (lf 7315234853) (lf 7315234853)) (node (lf 13893165199) (lf 8560081960708442816524) (lf 13893165199) (lf 13893165199)) (node (lf 1859763) (lf 9445732852826087604256) (lf 1859763) (lf 1859763))) (node (node (lf 1225023082331373580) (lf 878297596391964716) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 1466515) (lf 1112497969141694478) (lf 1466515) (lf 1466515)) (node (lf 12839492372788973043788) (lf 720654010268516366) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17249050869) (lf 8191345257408394657840) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319061) (lf 1008911878976176192) (lf 1319061) (lf 1319061)) (node (lf 12953493677) (lf 1112497971423395888) (lf 12953493677) (lf 12953493677)) (node (lf 130307766132901) (lf 693635711844433940) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408153) (lf 122060555403356) (lf 3408153) (lf 3408153))) (node (node (lf 55528357437477) (lf 1144052853146370172) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 1112516666074136668) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941613) (lf 108861986488346) (lf 1941613) (lf 1941613)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 774702708119928856) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693858444) (lf 8486529204579442917448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 8781541968785162420236) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114357) (lf 1153011673150816292) (lf 16712114357) (lf 16712114357))) (node (node (lf 117110136316053) (lf 1135001673426501676) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 1062947928283119636) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 8560027918612425900046) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106334) (lf 127550328799300) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86440483642843358226989070) (lf 1026930679290298440) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228341791) (lf 135802974158916) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 8707601874500905631764) (lf 131407277777095) (lf 131407277777095)) (lf 3424553)) (node (node (lf 810742502202319010) (lf 8412616109902717845544) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1477237857751474246) (lf 78074720927756) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 139104127590573) (lf 8117306070738196004896) (lf 139104127590573) (lf 139104127590573)) (lf 3490139))) (node (node (node (lf 13490266247) (lf 878307491057238046) (lf 13490266247) (lf 13490266247)) (node (lf 1071961176731410598) (lf 806222408020246540) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976533143) (lf 8707854071681992327180) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 8560280132286187012132) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1135002772938129454) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 98417028661280) (lf 3825639465) (lf 3825639465)) (node (lf 53332689952801) (lf 990869989521653774) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002361) (lf 1153051255569743940) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8191210140627843104910) (lf 1135023667417153620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862469153) (lf 135802974240838) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273269289) (lf 8707754996888236507156) (lf 57731273269289) (lf 57731273269289)) (lf 3359031)) (node (node (lf 8486285992611741450374) (lf 8265006130714777223212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 6493947545257412608012) (lf 1794243) (lf 1794243)) (node (lf 9372022478413690945710) (lf 87966299488288) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408231))) (node (node (node (lf 783713206178758790) (lf 878304193193394216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11215908654132681343016) (lf 9396215820) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832853203) (lf 81373390077966) (lf 14832853203) (lf 14832853203)) (node (lf 8523833403) (lf 8191246178216592326704) (lf 8523833403) (lf 8523833403))) (node (node (lf 1270046982769172498) (lf 900827140340645946) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 16711622825) (lf 1112485875990003748) (lf 16711622825) (lf 16711622825)) (node (lf 15369789603) (lf 1152999578523009038) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 8781695123058330501190) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 1144037463741677664) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933327044768) (lf 130853897093200) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835899561) (lf 90170288537626) (lf 136904835899561) (lf 136904835899561)) (lf 3178821)) (node (node (lf 128104984289445) (lf 8486529189186280128556) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315496973) (lf 738667309266403340) (lf 7315496973) (lf 7315496973)) (node (lf 958515) (lf 1044923081460154400) (lf 958515) (lf 958515)) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 8412724209487914467392) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223437) (lf 891789696731480076) (lf 6510223437) (lf 6510223437)) (node (lf 8389599349) (lf 792723699739787300) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 878304193461829676) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530132) (lf 1044933529370951694) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101305045) (lf 8117288046444081840142) (lf 15101305045) (lf 15101305045)) (node (lf 16980549853) (lf 8781650074967428808752) (lf 16980549853) (lf 16980549853))) (node (node (lf 1810593) (lf 1035935129564659776) (lf 1810593) (lf 1810593)) (node (lf 2072769) (lf 16577331248) (lf 2072769) (lf 2072769)) (node (lf 9003074085041039229092) (lf 7305631310497920057364) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277083) (lf 129757271130206) (lf 3277083) (lf 3277083))) (node (node (lf 88253503491431971867082756) (lf 6420241649148895789096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 1112516666208354398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162339885) (lf 1044919782925271066) (lf 59930162339885) (lf 59930162339885)) (lf 3260753))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 9371981927318366765128) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308434414017740820) (lf 999876089399083020) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547861) (lf 11006509092) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 878304193596047406) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 806241100657721370) (lf 1564851) (lf 1564851)) (node (lf 140202699612375) (lf 7305703364793423233038) (lf 140202699612375) (lf 140202699612375)) (node (lf 2105473) (lf 14764703812) (lf 2105473) (lf 2105473))) (node (node (lf 88521357582479) (lf 1135017070347386952) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 557107) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 96766955749396) (lf 131407143297191) (lf 131407143297191)) (lf 3195179)) (node (node (lf 1026919682631073957) (lf 8265096200508301541416) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 745551) (lf 8707502790911056789516) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 8781388857392947822624) (lf 69826438291503) (lf 69826438291503)) (lf 3342685))) (node (node (node (lf 13423149190) (lf 1008913529518686238) (lf 13423149190) (lf 13423149190)) (node (lf 1071961176664227982) (lf 806232303625043980) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 8707908114877520871436) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872496543863466164280) (lf 8707863092075386617892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1261038683667218452) (lf 900827139937992756) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543129) (lf 98417028759584) (lf 4362543129) (lf 4362543129)) (node (lf 70925010214945) (lf 1071934784022282254) (lf 70925010214945) (lf 70925010214945)) (node (lf 17249067233) (lf 1044943972181082182) (lf 17249067233) (lf 17249067233))) (node (node (lf 53328528793625) (lf 1035945575126450262) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806492703664705503264) (lf 1044943977214443590) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 66527500509225) (lf 1071938082557263892) (lf 66527500509225) (lf 66527500509225)) (lf 3506487)) (node (node (lf 57727649128485) (lf 7822320301741961707564) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925259) (lf 6051252709085342334988) (lf 1925259) (lf 1925259)) (node (lf 17248936169) (lf 1044923081460056096) (lf 17248936169) (lf 17248936169)) (lf 3178861))) (node (node (node (lf 7600842271574514024582) (lf 954870334661230632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702697) (lf 999897532962947084) (lf 11879702697) (lf 11879702697)) (node (lf 16846151899) (lf 8707529813608332689422) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 990888681219424304) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550660251) (lf 1026922978950807610) (lf 12550660251) (lf 12550660251)) (node (lf 8254873627) (lf 16577232932) (lf 8254873627) (lf 8254873627)) (node (lf 1876069) (lf 129751902421006) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 15838576720) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454617) (lf 1117018065000661092) (lf 123708011454617) (lf 123708011454617)) (node (lf 680003) (lf 16577691740) (lf 680003) (lf 680003)) (node (lf 136904835670185) (lf 7305703371390492999706) (lf 136904835670185) (lf 136904835670185)) (lf 3293509)) (node (node (lf 15637815465) (lf 9372080991117006307372) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 8117306059743079727116) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 122056528871456) (lf 2023669) (lf 2023669)) (lf 3424627)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 9298276011418640646208) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 1044912086343778316) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 8707655926492527198244) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836929063844724740) (lf 954870334929666092) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16443154597) (lf 806232304161914900) (lf 16443154597) (lf 16443154597)) (node (lf 1826911) (lf 9445453619753585475598) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 990900775847247940) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1810573) (lf 1135014321366990912) (lf 1810573) (lf 1810573)) (node (lf 2072749) (lf 1112511165563125808) (lf 2072749) (lf 2072749)) (node (lf 1099008067021611172) (lf 8560009907512451268628) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3440927) (lf 130857722298476) (lf 3440927) (lf 3440927))) (node (node (lf 99517145063587) (lf 8264925063722461151272) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466154191170060422) (lf 5460875833932270125068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845393964) (lf 129752707727386) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3391829))) (node (node (node (lf 1237127) (lf 1035935126880305176) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 9298167936022699835476) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 1152998479011381260) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991351) (lf 1062939679261327396) (lf 991351) (lf 991351))) (node (node (lf 10671562903) (lf 963877534318641198) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 135800021450778) (lf 1564823) (lf 1564823)) (node (lf 8265145767599913156766) (lf 8191147080333092323342) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808609) (lf 15972810820) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122608365609119) (lf 963886881576763476) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 122057803939908) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 81369229721620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440943)) (node (node (lf 6912598055) (lf 9298275998224501112872) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 5903624713299868942348) (lf 1695949) (lf 1695949)) (node (lf 13503584176538449985582) (lf 792721500716531744) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3318163))) (node (node (node (lf 1171595) (lf 1116999920575774750) (lf 1171595) (lf 1171595)) (node (lf 3288719405) (lf 1112485874379390988) (lf 3288719405) (lf 3288719405)) (node (lf 6241869907) (lf 9445795892225754628108) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315284664) (lf 11811717168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805780631) (lf 1008913530995081268) (lf 10805780631) (lf 10805780631)) (node (lf 12953526453) (lf 1112510064977739808) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668572) (lf 8117459183229922230286) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050849) (lf 122059079008326) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830169) (lf 1026943869671735392) (lf 6509830169) (lf 6509830169)) (node (lf 12953575585) (lf 2023504) (lf 12953575585) (lf 12953575585)) (node (lf 16712016103) (lf 127553281785876) (lf 16712016103) (lf 16712016103)) (lf 3350935)) (node (node (lf 10920940896786378440740) (lf 9371846803936382615596) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6241787981) (lf 87970325725196) (lf 6241787981) (lf 6241787981)) (node (lf 15906709681) (lf 891800692518862880) (lf 15906709681) (lf 15906709681)) (lf 3309933))) (node (node (node (lf 3288604687) (lf 1026913083346157608) (lf 3288604687) (lf 3288604687)) (node (lf 12953460905) (lf 1112519959240359948) (lf 12953460905) (lf 12953460905)) (node (lf 1810525) (lf 7305604285601620901902) (lf 1810525) (lf 1810525)) (node (lf 70926889607277) (lf 1071953475720052784) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1319067) (lf 1116999922454822970) (lf 1319067) (lf 1319067)) (node (lf 12953542837) (lf 1044933530847346724) (lf 12953542837) (lf 12953542837)) (node (lf 57731139018789) (lf 8560280120191559106574) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 1044956066809086032) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1144039662764933220) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 15838576691) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 8707655920994969059354) (lf 893035) (lf 893035)) (lf 3227975)) (node (node (lf 7181131821) (lf 8265006131814288850990) (lf 7181131821) (lf 7181131821)) (node (lf 5436465167) (lf 8781388846397831544844) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 140748226822176) (lf 2007219) (lf 2007219)) (lf 3375481)))) (node (node (node (node (lf 873787397950750854) (lf 123154631229507) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11611185293) (lf 8486457146985404858440) (lf 11611185293) (lf 11611185293)) (node (lf 14430134419) (lf 891789697402585100) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 11006410788) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268876947) (lf 1026927928967725100) (lf 10268876947) (lf 10268876947)) (node (lf 516119) (lf 1112485874916261908) (lf 516119) (lf 516119)) (node (lf 69825498701855) (lf 738668409583337486) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 1153030364848504900) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18144022454287) (lf 954873085252239432) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 1112518862144634928) (lf 4362592303) (lf 4362592303)) (node (lf 61029808365639) (lf 738671707312914452) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309861) (lf 8707908158857985982556) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 8265006128515753967656) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 6493893502061884063756) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676941) (lf 738678304382681120) (lf 15906676941) (lf 15906676941)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 878294296917508126) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 9372063005305799114848) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248672278) (lf 129751768203276) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 127554355527716) (lf 2040055) (lf 2040055))) (node (node (lf 14429642899) (lf 1026927929101942830) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 1062947928685772826) (lf 2023575) (lf 2023575)) (node (lf 53332690051153) (lf 9445525677347623534606) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590849) (lf 1153042459476590660) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122608365592719) (lf 1035944475614822484) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 130853897093188) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498697) (lf 1153002877057794068) (lf 57731273498697) (lf 57731273498697)) (lf 3424565)) (node (node (lf 15503532199) (lf 9150368781461153497132) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 81373255860236) (lf 1695939) (lf 1695939)) (node (lf 16040911023) (lf 8560081971703559094304) (lf 16040911023) (lf 16040911023)) (lf 3391845))) (node (node (node (lf 112161729912970) (lf 1144021518340046878) (lf 112161729912970) (lf 112161729912970)) (node (lf 35737416605737) (lf 98415686582284) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586587) (lf 6493920524759159963662) (lf 6107586587) (lf 6107586587)) (node (lf 8523849851) (lf 1062946276330995760) (lf 8523849851) (lf 8523849851))) (node (node (lf 828750302635278484) (lf 1116999922052169780) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526441) (lf 1062947929088426016) (lf 12953526441) (lf 12953526441)) (node (lf 140752589652128) (lf 990869989521752078) (lf 140752589652128) (lf 140752589652128)) (node (lf 17248821441) (lf 140750776959046) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329823) (lf 1117015865977405536) (lf 12953329823) (lf 12953329823)) (node (lf 12953460897) (lf 135804584968272) (lf 12953460897) (lf 12953460897)) (node (lf 16712016101) (lf 87971265249306) (lf 16712016101) (lf 16712016101)) (lf 3473729)) (node (node (lf 11879653543) (lf 8486511174787770613804) (lf 11879653543) (lf 11879653543)) (node (lf 7315497029) (lf 8707583855704349605900) (lf 7315497029) (lf 7315497029)) (node (lf 130857723297968) (lf 8707755003485306273824) (lf 130857723297968) (lf 130857723297968)) (lf 3244399))) (node (node (node (lf 5436088333) (lf 1134999474403246120) (lf 5436088333) (lf 5436088333)) (node (lf 483379) (lf 792711603165724686) (lf 483379) (lf 483379)) (node (lf 68725987057741) (lf 8559982882616152113166) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619420) (lf 127555160834096) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1269901) (lf 900827140743299136) (lf 1269901) (lf 1269901)) (node (lf 16980074677) (lf 1112519960850972708) (lf 16980074677) (lf 16980074677)) (node (lf 107598678076773038304280644) (lf 8707908115977032499214) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 1044957166320730192) (lf 3178773) (lf 3178773))) (node (node (lf 29139809902627) (lf 1135043454868357240) (lf 29139809902627) (lf 29139809902627)) (node (lf 97926090784102505085681668) (lf 17181892736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726115) (lf 990876586591420442) (lf 15906726115) (lf 15906726115)) (lf 3195211)) (node (node (lf 3288703013) (lf 9298185929530488422446) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 792710505600253964) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 8781641058972081029152) (lf 2056419) (lf 2056419)) (lf 3473785))))) (node (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 7315234829) (lf 7822320312737077985344) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 8707655913298387664908) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8781713116566119088160) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 810742500255236140) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 98415820800014) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441812044) (lf 7305631307199385174030) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 17249050861) (lf 8560280138883256778800) (lf 17249050861) (lf 17249050861))) (node (node (lf 14832378005) (lf 1008913531800387648) (lf 14832378005) (lf 14832378005)) (node (lf 1581237) (lf 98418102501424) (lf 1581237) (lf 1581237)) (node (lf 134705812644005) (lf 84672327663636) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424537) (lf 129757136912476) (lf 3424537) (lf 3424537))) (node (node (lf 55528894308389) (lf 1144052856904466556) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 1062970470351863900) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792478821) (lf 10335420442) (lf 68726792478821) (lf 68726792478821)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 878296495538143256) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9150611991234194735176) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 9445624755439914237964) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 891802891542118436) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295670933) (lf 1135014320024813612) (lf 14295670933) (lf 14295670933)) (node (lf 1515687) (lf 806232304564568090) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 8707601871202370748430) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 129749620490308) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86441664369572614550765582) (lf 1035937878545055816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 5369266227) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 792714902841458708) (lf 131407277777063) (lf 131407277777063)) (lf 3457321)) (node (node (lf 1026915284316102818) (lf 8486403086197690269736) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638012103) (lf 8117206980551277395980) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 8191093047033168429088) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178845))) (node (node (node (lf 13490266265) (lf 900827138461597726) (lf 13490266265) (lf 13490266265)) (node (lf 1071953480082833550) (lf 806225706555179020) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108007568553951430) (lf 8560289126291302236172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515496) (lf 8707854084876131860516) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330428900450345598996) (lf 1135014320159031342) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 135800424005664) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313297) (lf 999877188910612494) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249067261) (lf 13288210502) (lf 17249067261) (lf 17249067261))) (node (node (lf 8191210140627843072142) (lf 1144030866671910996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238511067168) (lf 13289021510) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 66527500738633) (lf 9932767252) (lf 66527500738633) (lf 66527500738633)) (lf 3408183)) (node (node (lf 1384489) (lf 9150449846254446313516) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 693631313797922828) (lf 1925315) (lf 1925315)) (node (lf 16040960233) (lf 10737975328) (lf 16040960233) (lf 16040960233)) (lf 3457383))) (node (node (node (lf 927828394254614662) (lf 864783491928686632) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318524526761) (lf 16577036300) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846135515) (lf 8117234003248553295886) (lf 16846135515) (lf 16846135515)) (node (lf 17114833147) (lf 8560181059691454447664) (lf 17114833147) (lf 17114833147))) (node (node (lf 1270064574955216914) (lf 954870335869190202) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 16711622809) (lf 98417297096740) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 120955809267726) (lf 15772475619) (lf 15772475619)) (node (lf 3326211) (lf 14764703824) (lf 3326211) (lf 3326211))) (node (node (lf 12953329817) (lf 1035953267949748324) (lf 12953329817) (lf 12953329817)) (node (lf 1597507) (lf 140749501890640) (lf 1597507) (lf 1597507)) (node (lf 16712016073) (lf 8707601877799440515098) (lf 16712016073) (lf 16712016073)) (lf 3195205)) (node (node (lf 12416524453) (lf 9150611975841031946284) (lf 12416524453) (lf 12416524453)) (node (lf 15906611405) (lf 7305649320498383061004) (lf 15906611405) (lf 15906611405)) (node (lf 1007699) (lf 1071944679627030560) (lf 1007699) (lf 1007699)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 9150593972437638709312) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223433) (lf 76971183210508) (lf 6510223433) (lf 6510223433)) (node (lf 8121131109) (lf 96768029491236) (lf 8121131109) (lf 8121131109))) (node (node (lf 7748434236364146507923) (lf 864785695783780396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 1112516660839645198) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16980386013) (lf 8560009904213916385294) (lf 16980386013) (lf 16980386013)) (node (lf 16980484317) (lf 8781695110963702595632) (lf 16980484317) (lf 16980484317))) (node (node (lf 1220749) (lf 1116998270033264704) (lf 1220749) (lf 1220749)) (node (lf 1482925) (lf 990890336124108848) (lf 1482925) (lf 1482925)) (node (lf 1062977070778040484) (lf 720657309608706068) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293467) (lf 130856782774366) (lf 3293467) (lf 3293467))) (node (node (lf 88255274378863047984037892) (lf 7379472340983537303592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1112518865231642718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590604) (lf 120956614574106) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3293521))) (node (node (node (lf 4764852231) (lf 1008913529116033048) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 9372062992111659581512) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283858) (lf 1044912086343876620) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547829) (lf 990882084149657636) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 878307492130979886) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 1112485875318915098) (lf 1466535) (lf 1466535)) (node (lf 122610245099679) (lf 792711605111881742) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841401) (lf 14898937924) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606352326807) (lf 1144024265844047944) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 1466436) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394310) (lf 8560081965106489327636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244331)) (node (node (lf 1368103) (lf 8412670153098246389800) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 8781289767206029213708) (lf 876623) (lf 876623)) (node (lf 69826438094895) (lf 9445471644047699640352) (lf 69826438094895) (lf 69826438094895)) (lf 3162463))) (node (node (node (lf 109962438312070) (lf 1026907585788018718) (lf 109962438312070) (lf 109962438312070)) (node (lf 1450033) (lf 1112477078286237708) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 8781695091172493295628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 8781695104366632828964) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1261038684137005078) (lf 954870335466537012) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8120705081) (lf 16577200160) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 1152999578522910734) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249067201) (lf 1062958370958999622) (lf 17249067201) (lf 17249067201))) (node (node (lf 4362346527) (lf 1117010368419266646) (lf 4362346527) (lf 4362346527)) (node (lf 96718788228421268019740704) (lf 1112516664597741638) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282128667113555558440) (lf 1153002877057892372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522871)) (node (node (lf 57728185999397) (lf 8412616112101741101100) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478226382986) (lf 6493974566855176880140) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040927409) (lf 1062937480237973536) (lf 16040927409) (lf 16040927409)) (lf 3195245))) (node (node (node (lf 2214715405) (lf 963877533915988008) (lf 2214715405) (lf 2214715405)) (node (lf 12953460911) (lf 1044933529236733964) (lf 12953460911) (lf 12953460911)) (node (lf 14967070875) (lf 6051225688587089690638) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 999895880608383024) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618172539877081226) (lf 1026927929907249210) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11585104751532957909018) (lf 990890335318802468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162520101) (lf 130851414065166) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178765) (lf 15972810832) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079192) (lf 1135032459752079460) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 811075) (lf 16577708126) (lf 811075) (lf 811075)) (node (lf 9150634525732254580904) (lf 792718202181648410) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342661)) (node (node (lf 15637881001) (lf 8412526041208705155118) (lf 15637881001) (lf 15637881001)) (node (lf 5436465223) (lf 8191093036038052151308) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 127554087092256) (lf 2056437) (lf 2056437)) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 11879686285) (lf 9372062987713613070400) (lf 11879686285) (lf 11879686285)) (node (lf 102157552558725185994768402) (lf 1062926485121695756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566549) (lf 8781442902787499622436) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981044251920580612) (lf 1008900883859898412) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 1112477078823108628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701915) (lf 6493992582353198022670) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457138711704186634747966) (lf 999907975236206660) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 990879889287708812) (lf 1144019867797536832) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1135012671697354924) (lf 1044933531652653104) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1892455) (lf 8781370836397368541204) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 140753327095916) (lf 3490079) (lf 3490079))) (node (node (lf 125905424130211) (lf 9297942731852075089960) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 5682236762817187397644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944442740780) (lf 130852219371546) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3490133))) (node (node (node (lf 1368199) (lf 1116999920173121560) (lf 1368199) (lf 1368199)) (node (lf 131403519221927) (lf 9371954912317672259668) (lf 131403519221927) (lf 131403519221927)) (node (lf 134155184283796) (lf 120955675049996) (lf 134155184283796) (lf 134155184283796)) (node (lf 1040503) (lf 1071946878650286116) (lf 1040503) (lf 1040503))) (node (node (lf 10268893319) (lf 1008901983371526190) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 999897533902471194) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161129118) (lf 8560081961807954444302) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 17180917828) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 87421577519247) (lf 1008922877850550356) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 127555362160708) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 9932668948) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801)) (node (node (lf 11342766243) (lf 9372080988917983051816) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 6493920523659648335884) (lf 1679555) (lf 1679555)) (node (lf 17114718443) (lf 96767761055776) (lf 17114718443) (lf 17114718443)) (lf 3490145))) (node (node (node (lf 1269899) (lf 1134993976845107230) (lf 1269899) (lf 1269899)) (node (lf 35737416622121) (lf 98415686483980) (lf 35737416622121) (lf 35737416622121)) (node (lf 8255152219) (lf 9445804899425009385484) (lf 8255152219) (lf 8255152219)) (node (lf 1121531563521933496) (lf 990888681219326000) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805780629) (lf 1026919680415924276) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 999887084515123232) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564941984) (lf 8191246159524894654478) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 127556637229126) (lf 17249018081) (lf 17249018081))) (node (node (lf 53330676293657) (lf 1026943873429831776) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 120958292295760) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638257865) (lf 129752305074196) (lf 15638257865) (lf 15638257865)) (lf 3375425)) (node (node (lf 10920940896786848227366) (lf 8265096202707324796972) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7315529805) (lf 8117288045344570212364) (lf 7315529805) (lf 7315529805)) (node (lf 17248919729) (lf 108862389141536) (lf 17248919729) (lf 17248919729)) (lf 3342701))) (node (node (node (lf 5436088335) (lf 1026927928699289640) (lf 5436088335) (lf 5436088335)) (node (lf 864788446912544936) (lf 806225706689396750) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332555817045) (lf 84671925010446) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558125) (lf 1153018270220681264) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14832378011) (lf 1135009370007896122) (lf 14832378011) (lf 14832378011)) (node (lf 12953542829) (lf 1112516662316040228) (lf 12953542829) (lf 12953542829)) (node (lf 64328745918533) (lf 8707854072781503954958) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293453) (lf 1062970465587003472) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 1117019164512288870) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 15839158380) (lf 55531042054213) (lf 55531042054213)) (node (lf 909419) (lf 891797393312874522) (lf 909419) (lf 909419)) (lf 3293511)) (node (node (lf 1342104577880981538) (lf 9371846805035894243374) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6375989319) (lf 9445471633052583362572) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 8191345248612301635616) (lf 2056439) (lf 2056439)) (lf 3408249)))) (node (node (node (node (lf 1409392645) (lf 125353654517827) (lf 1409392645) (lf 1409392645)) (node (lf 15906218149) (lf 9371900862525073948744) (lf 15906218149) (lf 15906218149)) (node (lf 14698569875) (lf 108861046964236) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 990882084149559332) (lf 16980582645) (lf 16980582645))) (node (node (lf 117110136283283) (lf 1035935128222482476) (lf 117110136283283) (lf 117110136283283)) (node (lf 319511) (lf 98416223354900) (lf 319511) (lf 319511)) (node (lf 69825364451415) (lf 90169483231246) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887615) (lf 655428) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52229017165851) (lf 963880284506996808) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 1071955129416925232) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563847118798918) (lf 738671708118220820) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326245) (lf 9445777921807710224476) (lf 3326245) (lf 3326245))) (node (node (lf 125905692598437) (lf 9150449844055423057960) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 639588117464072204) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 7305649331493499338784) (lf 15906676909) (lf 15906676909)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 878296495940796446) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 9372081019704308629600) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 130851279847436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 129753378816036) (lf 2089207) (lf 2089207))) (node (node (lf 10671546503) (lf 1035935128356700206) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 806234503990509600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 891790796243107854) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889394241) (lf 1044957166320730180) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 7010483411371519295630) (lf 1117009265149542484) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 135805658841156) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498665) (lf 891794095449096212) (lf 57731273498665) (lf 57731273498665)) (lf 3473717)) (node (node (lf 11745419427) (lf 9297942734051098345516) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 8191020978444014092300) (lf 1794255) (lf 1794255)) (node (lf 17114718415) (lf 8707655924293503942688) (lf 17114718415) (lf 17114718415)) (lf 3457381))) (node (node (node (lf 1171471) (lf 878296496611885096) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 135799081926668) (lf 3288703017) (lf 3288703017)) (node (lf 8255135771) (lf 666610814739972110) (lf 8255135771) (lf 8255135771)) (node (lf 8389615723) (lf 1071953475719954480) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1112518861070893088) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 1044913185855504398) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171569856) (lf 8560289158177139441734) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15100813471) (lf 1135030260728823904) (lf 15100813471) (lf 15100813471)) (node (lf 17248559281) (lf 127555362160720) (lf 17248559281) (lf 17248559281)) (node (lf 15638241481) (lf 6493992588950267789338) (lf 15638241481) (lf 15638241481)) (lf 3506497)) (node (node (lf 15637749927) (lf 9150593961442522431532) (lf 15637749927) (lf 15637749927)) (node (lf 5167947789) (lf 8781370831999322030092) (lf 5167947789) (lf 5167947789)) (node (lf 140753462198448) (lf 8781541979780278698016) (lf 140753462198448) (lf 140753462198448)) (lf 3260783))) (node (node (node (lf 5436219405) (lf 1135014319756378152) (lf 5436219405) (lf 5436219405)) (node (lf 1482931) (lf 806241099852414990) (lf 1482931) (lf 1482931)) (node (lf 105181121531399715726983244) (lf 8707556835206096961550) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249050875) (lf 129754184122416) (lf 17249050875) (lf 17249050875))) (node (node (lf 14832328845) (lf 954868683447631936) (lf 14832328845) (lf 14832328845)) (node (lf 1532077) (lf 98418102403120) (lf 1532077) (lf 1532077)) (node (lf 107598678076773038304280612) (lf 8781695092272004923406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 1071978764487606352) (lf 3227925) (lf 3227925))) (node (node (lf 55528088969251) (lf 1135043458626453624) (lf 55528088969251) (lf 55528088969251)) (node (lf 97926681079912863791333380) (lf 999920075568562268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846266603) (lf 1044919782925172762) (lf 16846266603) (lf 16846266603)) (lf 3244363)) (node (node (lf 3288702989) (lf 9371846808334429126708) (lf 3288702989) (lf 3288702989)) (node (lf 7449731087) (lf 96766418878476) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 9445723845626832846880) (lf 2056403) (lf 2056403)) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26941055082509) (lf 9371846814931498893376) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972559) (lf 8781442889593360089100) (lf 14966972559) (lf 14966972559)) (node (lf 9224480056518695862450) (lf 792723698934480932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 878300894926897196) (lf 1812111379) (lf 1812111379)) (node (lf 64324987297813) (lf 12013649934) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890928845) (lf 720654011073822734) (lf 123709890928845) (lf 123709890928845)) (node (lf 17249050845) (lf 8707854091473201627184) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319053) (lf 1026926277485690944) (lf 1319053) (lf 1319053)) (node (lf 16980123829) (lf 135801497845808) (lf 16980123829) (lf 16980123829)) (node (lf 134706081079461) (lf 6051252713483388846100) (lf 134706081079461) (lf 134706081079461)) (node (lf 3490073) (lf 130856648556636) (lf 3490073) (lf 3490073))) (node (node (lf 55528894341157) (lf 9371846792941266337816) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359175) (lf 1112518865097424988) (lf 56629748359175) (lf 56629748359175)) (node (lf 68726792429645) (lf 990876586591518746) (lf 68726792429645) (lf 68726792429645)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 878307490654584856) (lf 4630814725) (lf 4630814725)) (node (lf 3288719375) (lf 9371972920119112007752) (lf 3288719375) (lf 3288719375)) (node (lf 12544308438262509879364) (lf 9395896332) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 8560181053094384680996) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250813074) (lf 1144021519279570988) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515671) (lf 806234503587856410) (lf 1515671) (lf 1515671)) (node (lf 123710025162911) (lf 9445471634152094990350) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099733975230) (lf 130849266335812) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88521357615247) (lf 1117002671837872200) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228243487) (lf 12013142084) (lf 4228243487) (lf 4228243487)) (node (lf 128108608413863) (lf 7305703368091958116372) (lf 128108608413863) (lf 128108608413863)) (lf 3522857)) (node (node (lf 1026919682362613922) (lf 9150485872852442087464) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15570903238) (lf 8190993956846249820172) (lf 15570903238) (lf 15570903238)) (node (lf 1957999) (lf 8560027928508030550048) (lf 1957999) (lf 1957999)) (lf 3195229))) (node (node (node (lf 11275534470) (lf 954870333990141982) (lf 11275534470) (lf 11275534470)) (node (lf 1071961176731410574) (lf 1112470481216372748) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1108007568553951382) (lf 8781650055176219508748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 8781641061171104284708) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1261025489527685140) (lf 1144021519413788718) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8120639541) (lf 891811143248035872) (lf 8120639541) (lf 8120639541)) (node (lf 53332555735073) (lf 1044913185855406094) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002337) (lf 990900775847329862) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1318945) (lf 1008923977362178134) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568816) (lf 999907980940656710) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500738601) (lf 999880487445594132) (lf 66527500738601) (lf 66527500738601)) (lf 3424567)) (node (node (lf 57727112241189) (lf 9298023798844391161900) (lf 57727112241189) (lf 57727112241189)) (node (lf 1925339) (lf 84671790792716) (lf 1925339) (lf 1925339)) (node (lf 17248936173) (lf 990879885126303776) (lf 17248936173) (lf 17248936173)) (lf 3539303))) (node (node (node (lf 927837190347636870) (lf 878307491728326696) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11879702701) (lf 990890333708189708) (lf 11879702701) (lf 11879702701)) (node (lf 14832853147) (lf 8191020979543525720078) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 8707755012281399296048) (lf 16980598971) (lf 16980598971))) (node (node (lf 1270064576834265106) (lf 1008908580441292858) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9150449853405299277976) (lf 135800692441124) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504007331) (lf 122055320911886) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 14898937936) (lf 3514795) (lf 3514795))) (node (node (lf 15100813465) (lf 1035953271707844708) (lf 15100813465) (lf 15100813465)) (node (lf 565315) (lf 14764703795) (lf 565315) (lf 565315)) (node (lf 16712016041) (lf 8781388854094412939290) (lf 16712016041) (lf 16712016041)) (lf 3227973)) (node (node (lf 15637749925) (lf 9298276000423524368428) (lf 15637749925) (lf 15637749925)) (node (lf 14832738445) (lf 738667310071709708) (lf 14832738445) (lf 14832738445)) (node (lf 679987) (lf 1153009474127659040) (lf 679987) (lf 679987)) (lf 3359091)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 11879686309) (lf 9298167925027583557696) (lf 11879686309) (lf 11879686309)) (node (lf 12396644407632502292552) (lf 9395798028) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121131093) (lf 8117360116132747804708) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 878307491996762156) (lf 1220629) (lf 1220629)) (node (lf 12416622757) (lf 1062947927880466446) (lf 12416622757) (lf 12416622757)) (node (lf 16980353237) (lf 8707583856803861233678) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 108857020432452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832279693) (lf 1116999922857476160) (lf 14832279693) (lf 14832279693)) (node (lf 16980025517) (lf 1112510066051481648) (lf 16980025517) (lf 16980025517)) (node (lf 1099005867797004452) (lf 87970862596116) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3326235) (lf 140752387571806) (lf 3326235) (lf 3326235))) (node (node (lf 88255274414894044026257412) (lf 8264916056523206393896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7896134315035445444742) (lf 1071984266676387944) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788191944845590572) (lf 122056126218266) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277139))) (node (node (node (lf 4764917767) (lf 1026904287253135384) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 9372081006510169096264) (lf 7449468943) (lf 7449468943)) (node (lf 120960574963860) (lf 1062926485121794060) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443416757) (lf 999889283538616356) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838725143) (lf 900827139535339566) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 98416626008090) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 96766553096206) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841377) (lf 15570108484) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 105014166282383) (lf 1144024264971190339) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575599) (lf 2023492) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 8707655917696434176020) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309867)) (node (node (lf 3154452519) (lf 9150593959243499175976) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 9445372553860781031436) (lf 876635) (lf 876635)) (node (lf 13503584176538450182222) (lf 792721499911225376) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3211615))) (node (node (node (lf 13423149208) (lf 1026927928028200990) (lf 13423149208) (lf 13423149208)) (node (lf 26941189365801) (lf 806234502648332300) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794139) (lf 9445777877827245113356) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 891809487940780080) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1261038684137005076) (lf 963877534721294388) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8120639529) (lf 990879885126164512) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490593) (lf 891790796914212878) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249050873) (lf 1071965570347958342) (lf 17249050873) (lf 17249050873))) (node (node (lf 53330676293663) (lf 1135024766928781398) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664302850080) (lf 1112518863621029958) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15638257893) (lf 120956211920916) (lf 15638257893) (lf 15638257893)) (lf 3359035)) (node (node (lf 10920724719606218145828) (lf 8486403088396713525292) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679437) (lf 720652910756888588) (lf 1679437) (lf 1679437)) (node (lf 17248936113) (lf 1071944679626932256) (lf 17248936113) (lf 17248936113)) (lf 3244397))) (node (node (node (lf 3288457229) (lf 1008898684836642856) (lf 3288457229) (lf 3288457229)) (node (lf 11879686313) (lf 1062947927746248716) (lf 11879686313) (lf 11879686313)) (node (lf 14698569883) (lf 6493947546356924235790) (lf 14698569883) (lf 14698569883)) (node (lf 9372081034554964132026) (lf 1044931877553176624) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10805797013) (lf 1035935129162006586) (lf 10805797013) (lf 10805797013)) (node (lf 16845889723) (lf 999897534573559844) (lf 16845889723) (lf 16845889723)) (node (lf 59930430971973) (lf 140747018862606) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195149) (lf 17180917840) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 15570722920) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 96767358402586) (lf 7449976939) (lf 7449976939)) (lf 3162439)) (node (node (lf 8560118009301034123428) (lf 8412553062806469427246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6376005711) (lf 8560027917512914272268) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 129753110380576) (lf 2007267) (lf 2007267)) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 9372081002112122585152) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 1071933684510654476) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 891802890871013412) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840614172431630340) (lf 1008913530458210348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516153) (lf 806234503185203220) (lf 516153) (lf 516153)) (node (lf 69825498701911) (lf 738668408778031118) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634616894) (lf 1044943972181000260) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1112516663121346608) (lf 1564735) (lf 1564735)) (node (lf 57731273482279) (lf 9445453623052120358932) (lf 57731273482279) (lf 57731273482279)) (node (lf 3178789) (lf 8560289170271767347292) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565667) (lf 9371729708147047514152) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 5903597691702104670220) (lf 1646665) (lf 1646665)) (node (lf 15906726117) (lf 8560289133987883630618) (lf 15906726117) (lf 15906726117)) (lf 3539285))) (node (node (node (lf 1630343) (lf 1135014318682636312) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 9150621006130030886998) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 122055186694156) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 120957285662756) (lf 974951) (lf 974951))) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 1044933530176258074) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 8707655914397899292686) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023611969) (lf 1044956066809086020) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122606218076303) (lf 1026937272601968724) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 135805256138820) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 990873288056537108) (lf 1908841) (lf 1908841)) (lf 3375413)) (node (node (lf 11745435815) (lf 8264925065921484406828) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 666609715228344332) (lf 1794253) (lf 1794253)) (node (lf 16040943791) (lf 8117360113933724549152) (lf 16040943791) (lf 16040943791)) (lf 3514795))) (node (node (node (lf 1155085) (lf 1135014319085289502) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 135799081828364) (lf 3288719401) (lf 3288719401)) (node (lf 6241869851) (lf 5903624714399380570126) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315186360) (lf 999895880608284720) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416393365) (lf 1026927929504596020) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1044933530578911264) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564941984) (lf 9445624756539425865742) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018049) (lf 129755660517446) (lf 17249018049) (lf 17249018049))) (node (node (lf 6510092321) (lf 1035951072684589152) (lf 6510092321) (lf 6510092321)) (node (lf 12953526449) (lf 135804450734160) (lf 12953526449) (lf 12953526449)) (node (lf 15638257833) (lf 130851816718356) (lf 15638257833) (lf 15638257833)) (lf 3408193)) (node (node (lf 10920940896786848227364) (lf 8412670155297269645356) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5436448781) (lf 8191075021639542636556) (lf 5436448781) (lf 5436448781)) (node (lf 17248886961) (lf 8117459193125526880288) (lf 17248886961) (lf 17248886961)) (lf 3162479))) (node (node (node (lf 5436219407) (lf 1035935127954047016) (lf 5436219407) (lf 5436219407)) (node (lf 1466419) (lf 806232303759261710) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 8117261024846317568014) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492573) (lf 120958090969136) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10403094669) (lf 1135014320964337722) (lf 10403094669) (lf 10403094669)) (node (lf 1581243) (lf 1062947929356861476) (lf 1581243) (lf 1581243)) (node (lf 59930162274341) (lf 8560289127390813863950) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326221) (lf 1071977664975962192) (lf 3326221) (lf 3326221))) (node (node (lf 1017911383462019235) (lf 1135033563021803622) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042086981) (lf 16577822828) (lf 55531042086981) (lf 55531042086981)) (node (lf 876643) (lf 84667764604954) (lf 876643) (lf 876643)) (lf 3457353)) (node (node (lf 1342130966160048162) (lf 8412670156396781273134) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449731143) (lf 792710504794947596) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8560280130087163756576) (lf 2023651) (lf 2023651)) (lf 3424633)))) (node (node (node (node (lf 2483134469) (lf 878288798956634136) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 9371909869724328706120) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 8191246158425383026700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 1044925280483311652) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147957909) (lf 1116987274916986924) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123072213014) (lf 98416223453204) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 8117306060842591354894) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 120952453726276) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52229017165839) (lf 1008916280780783688) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523358271) (lf 1112519961656279088) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 90169885884436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375401) (lf 8707908159957497610334) (lf 3375401) (lf 3375401))) (node (node (lf 125906229469349) (lf 9371810772940340330536) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 7305550241306580729868) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484301) (lf 738678305187987488) (lf 16980484301) (lf 16980484301)) (lf 3490135))) (node (node (node (lf 13355901063) (lf 878297595452440606) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 98418102820912) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248573974) (lf 140746884644876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023655) (lf 130852890460196) (lf 2023655) (lf 2023655))) (node (node (lf 14429708439) (lf 1116988374428614702) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 806241101060374560) (lf 1515577) (lf 1515577)) (node (lf 53332690051105) (lf 78070694838286) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926620958785) (lf 1071984262045827140) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8191075032088930599054) (lf 1117009268907638868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 140749501890628) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755017) (lf 108861583835156) (lf 66527500755017) (lf 66527500755017)) (lf 3506485)) (node (node (lf 15503515811) (lf 9371729710346070769708) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 8781316788803793485836) (lf 1925327) (lf 1925327)) (node (lf 17114718383) (lf 8781442900588476366880) (lf 17114718383) (lf 17114718383)) (lf 3539301))) (node (node (node (lf 3154370575) (lf 878297596123529256) (lf 3154370575) (lf 3154370575)) (node (lf 4362477613) (lf 9395658764) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608357357961242) (lf 7305577264003856629774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 891809488611885104) (lf 8389615675) (lf 8389615675))) (node (node (lf 32437673615379) (lf 1144021519816441908) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711688377) (lf 1153019921635999776) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 1062927584633421838) (lf 7181475939) (lf 7181475939)) (node (lf 3162371) (lf 8781650087062056714310) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 17248559265) (lf 135805256138832) (lf 17248559265) (lf 17248559265)) (node (lf 15638241449) (lf 738675005847797786) (lf 15638241449) (lf 15638241449)) (lf 3522881)) (node (node (lf 101716705222821) (lf 9298167914032467279916) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315628109) (lf 9445453618654073847820) (lf 7315628109) (lf 7315628109)) (node (lf 140753462165680) (lf 10738073632) (lf 140753462165680) (lf 140753462165680)) (lf 3285391))) (node (node (node (lf 5436219425) (lf 1144021519011135528) (lf 5436219425) (lf 5436219425)) (node (lf 1532083) (lf 98415820701710) (lf 1532083) (lf 1532083)) (node (lf 12839366271999406669900) (lf 9445426598155821203470) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 16980599021) (lf 130853695766576) (lf 16980599021) (lf 16980599021))) (node (node (lf 1810587) (lf 954870336271843392) (lf 1810587) (lf 1810587)) (node (lf 16980074669) (lf 135801497747504) (lf 16980074669) (lf 16980074669)) (node (lf 107598678058756990325784612) (lf 9445777878926756741134) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277077) (lf 1062977062656868432) (lf 3277077) (lf 3277077))) (node (node (lf 55528894275619) (lf 1144050654123114616) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115943859833552900) (lf 1112511168515915868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943843) (lf 1153006175592677402) (lf 16040943843) (lf 16040943843)) (lf 3260747)) (node (node (lf 7315267629) (lf 8412670159695316156468) (lf 7315267629) (lf 7315267629)) (node (lf 14966972615) (lf 8117360102938608271372) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 8560289137286418513952) (lf 2056371) (lf 2056371)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p27765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e4643501981663e723e6c7cd10061e1a80bc1b70485405632080bf08911bf63f886fc8e131c24809c8010ec5404606d900f854a090a3cec7f90f3940360188f6ca01700c4025457f879a16042bf860680d3014c0344edf8f263b3c1fd8ec88f270fc41f78ede8e071c0c3c94ccf983601bc667469b899e1a6a804c6a10969401e06c81e5009d40161b98606a0073d943e5500181aa012237bc7530ded1e9e40187a69ffb01447fe4fff80a63ff601880649ff70ab4301852e8a9b15341be470b8fbe1c2a34dc69b096919f633e86830c0d3fe610782749fef0ed41dc8ff385060a0400d4f379e6e164a795cf911e553ebe78184c71bd53e76025804905c2036a7c8c12b025e0af27c3c1b10a3d3e0e1f1801d1ceb016479b85908fa71ecc3e949839dce339c0388c3692ff02ec22349598c7a0ce47c846a78c7a1a9a48acf8712b22444356891492b31ad435d8982921b24347ce8f8312b11e0e3c183b091e31d943c346538c76194a45fcfe502d222fa461c0531f8515ae31d856a917f22fc31d8ff31fca00240b280490ad6011a45fcff3181222fc7d787411fae23c447a88c303e20c2445148f19fe6302445f8faf1fae1d0435c88e7061239d245fcff3181225ec4ac86af12fe1d047eb88f1117e0c240f8889e9feb18ec2b287328caf18ec32b4ff386be3f967f28053190201445e680711b653fc616e82db008d3fbe40187cc9ea718ec7a94fd980aa014c7ec4fed85ca3d4a7f0c5671fc13fae19986cd06c53dd6009801100120f0405b8f7485db09ec176485980aa014c15382a30279210618c831f10821d0442c4fe98eaa2036407880c9fcb01440298fe51fcf2e6c03d8cac9fcb01b403a8bfa9fc71594025490d9f3a24327f0c63b05c619427efc2b306c539d645a81f1112932ee04380e48ecb200c3b24c0980a632ec0288e7518113f7607285b59e721bb22b5c56b0b693f6e37b87530ed93f6619d8241056e04f273ac0711ce93f5e0298faa8ebf1d7c3b0880a8e771fe439d4fd581220a2a3a7c80f0e9d3f4e0db8241054607ba62dcc5b1a5201c45da4fd180e2370a7cdc55f1f353f3e6098fcd998e01c47514fcb8aae3f22732ce6f1cca0e6472c4fc9837614c27e1c32f1f853f1e7cf828a9f8b18f425286a7056611327e1c1b704d209027e0c63b0ac619427dfc051185e3eee1008e329f6f18942cc868e9f4318cc1638fa084970cf42df81b704953ece31d82e30c3a159c3284fad8ace1f9a255cfad09551e66319860f1e66192c7dd87989e870a7c7a1871e9f5b3eb47d949418c16183c4a0474186723eda374c6e90e810a2e13c828a9f7b201c3c94fbb901e1fca7d4c2cf0c663ea2392c7e50e493ee602982671f553ede02a8fb584fe19ac1784fb3922a1afc4b04fb18eb21fde3fc87f69f5f3ebc4b086ad12b93ebe35c86b313053eb635986b512053eae2df82449f5307543258fa78e4a1f943fd4fa58b3a069a7d1c2cf0c6609e430881811f43192c1448f9f8e721fd27cecf9d12ba1aec4814f9d8d721afc488414381660cc409e413f827e0acc0a14f9b8c4a16642848f998bf61a3a7cbc6e90ebd1f163f287c48fcf18ec31182d90ca11c0e40387028dd71bac3f385e89f2b1ce43814f938eae1ce640387389f2319ac35347438dd61d0c14f4f8f8eb21c8e3fc87228f83203c3e047058e0a1fe43ac47078bfe0af2373c6e70e0d3e3613f863d0cd6181a442c8850306060446a488591320614442429584fa0a527c5ce5b0cee39527c2c0511f0a3e26100820318093e1e4bd897f0d6224327c2c0511c27384c1028be09f071af44bd4f81901e1e62123c6650d49091612282b1048d27864f080949edf05cc0e149e18ed21bfe3ef86fe933f18ec30f8f768f9318ec3e4451386360d3414f8f430ea9139e31d8f6e837f18fc0df84e70a5d143628685ef0a2526764cf899b0d6626723e4c2e30c421952371c9c30d6a27822a6c76b0a9a1b8c3e4421f80a2087c1f4805a9eff1f3c7bec7f10ecd10fe31c843e8e670b7c32b423184620a7c39987f90e8d0e461b783908cd318ec2dac2e30cad12ae4bf89590d6e243221ac6410b6a0f3420c84ab0cd2111c15986a6885f10bc2f884349ef7084402d4f79837614ca7bbc2e30ca93dd605980b109660f2400d4f73814610c27b8c2e50cad3dbe17286549edb014c0334f6b838213842974f698c3e193a7b3c0bf095e0cfc22385fd0d4d3cb6029806500ce012c02480bf06760b847964f6590021ca27b1c6ed00b13d861ed84ef0b213d7e3798f5d8fbe1ea27adc36707b613dc013837c8e5f1b8c3974f598af20f320c7c02706ce0df40c78f578ed61c6e3d9871a8e57200c3954f558aea08a40fb4f538c3a194a7a8c027039613cc0c64f4f83d6012a7a6c2e103dd3d2e40387e88edf20043b74f498016012a7a3c5730b213d1614f87371e87203c3a14f4183c2012a79fc72910021bb279ec1e700953cc619f86651e613cee06982bc9e7320043844f378fa61ecc37a47198fe21c6214dc29905360d2279ac4790c2a19ea3dac7b70f693cce208843a9e6318f425486c70d4d3cbe04d801a9e5b18fc0dd82bc9e57102403545c18c7a1704794c1c10a693c9e1608279030e0a22792c0b7088d28de31b8639146d27c618c831b13e13c8e16083468a3f137428f41918322006a322c6330c89) (q (ReplayFast.packedGroup 6 0x21c22b9032a163080c1ea857309e216447ab871d8e3a1f527abc171031915fe1b7857e9e97009c2798f511eae0df23c1c3671e9500162b987830e1e1cc400250af9eae06327b0c1ff1ec141961fb9064a15b1f84855c13900c9001600280e4a15315cc0ff90090b21429e2b98778a14b3ff419d900c8277101c09d8ffc8aff10042bf50a38ae607fc0fb50a18ae607da2dec403006e16f2002c00503ed41361ec842520a61ea4826509f858e191a7a5c4ef1e954276394837ca0f3021c83c509b8cd60ce43525053804a414a84cc407026e3ff284bc7ad0cf1086610c805aa0334064024509589ee423a849c0310fc21fe406b9028a12302fc225508f8ade164222ac45505d940be0ee902e8a1718942854f618ae63d82846c45921170fec3a450838062420c84245bd871e16f41c847e180ca1f847b65089874e4202843d06700b142160188806a10701947b680d701a21f8619d87e0a10300c47a0504d897e413283fc2251ed941f6220841ea0f7066400d5079823a116407250778aea07da83ac40900c93b7e1fb8ede9f7b104421d84291f7a1e6a839c7430e3e0752837c36f20dd41c604380948a47100429142eb85d20bac033506f8af23bf2836c20100b141863119060a0d704c42038ffea0d3102401d8f911ffd08ee204823aa0cf3f6c1be40978afa15ec3034085802a02140d18285012d3dce100857502e23dca3d7c7790f5d41962ba8778a0c71804223504987ee4122830c2d90ca5417e00a81a488df11bc303505d8aea1d22829c3d920a5416e2048ffca0b3100c7b6438d80060e3282bc03102b204bc09587f9008d4156279837ca0a710941bd505180ca00e415e504f8ba6143a385c70b07614136228847e9e77036479d504b88860302824c4f307360df428c87630ede0e32821d0431975411e0f380469eff00947bf46e18fa61b82822c08707b60d9c2b983b10e160392821c70906fd41060b881f6a07f1d8c22b8748a07b00dc00d503b811a006a819c57302e2001e0038782a0131d243e54ffb8dce0332409c81303ed3fd63a487a508fd3e8681980469eff16447bf837e90271cc43c147538d2e1d4c4094f878f761f0a7bdc39700953dce11781f69edf05cc00d4f33803a0162796c52b1edd1016236840486ff10941bf4f2b89c2142a791c0d30ff13b7e28c838c901f0e342d887758f661dd2403c1e1008d08ee11d8f6c900b11643e7480388020e3a400c403007a01aa292c5250385148e29183908ff3076c0f482bc8fe3100c01e80648fdf0f747b1454d86ce15323f6c0531e5516f60188f2c886b16f421a47cf803a1f3a34dc6111f411016202869a8fd7101480447e98c6e3e1a3f2c1fb1f111f7e3178f728faf01447bd451f8c6e147a290c6370a41147631b851c86f70d9c1bd437f86ce0dfa1bcc36706f10df61b3837c887718e421d47b78c723cca324c6330c911936319864c8c8f18cc323464b8c66192a21ec63908791a5e31a86968d3318d434c46958c6a1a521c4c36907110e361b4838c851309e4144428d84f20a321c5c36907151e4e18c8f228efb3b7c3b0c3ed0f251c9e3b087268ea71fe43be46e58ff21b92003c753000d1cc63a987308e3b1d4c38e470f8ea61c3a3bcc8030ef1117e3db845e8f3f1edc3cf47958f6e1e523dec7e50f791be63f286f88eef1f943bb47bb900e1fa23d6c80710091e8e40387ba8e23203c38844158fbe10523b9c7f10ee51d2640087488dbf200436f478f90021f5a3c0c8010f5917a63f785e88eff1fb42f4477d8fd617a222fc7a308bd10563c7841487631dfc1d8477b8efa0ec23bcc77b07611d2e3c083b08e931de41d8429f8e960a7a3a3c749053d1b963a3829e800f1b9400346e18dc2001a36fc6df000d3fb602a8053027d3d2e1ed8f4a9fbb18ec7f64fcb8dae3fd27e4c63f1f913f0631f8fca92ff106c4bf42478c7a091a7d9c2e31f813d9e31e8f669ed318ec7b447338c761cca7bbc63b1eed3dae31f8f6a9ef318fc7bc40ed80aa03b21cac36f0729018e029806280d7014c03546a38c7a1a8a178c27f05e11a9631e86a4883f0dc420f46558c761952328c63b0ca1193e31d864e8d5318f4354408d85060232298c63f0a613ca631f8f288a6b18fc29a452d8c7e14b2793c6191e4d14be31f852e8a6718fc299439386de0e4a1c7c36f071d13a61b984e882ef0a040bb406580a6019202dc05100b53c963208f24888b1904222444d8c821132223c641088d112e320844a8077102401d45f98bf23fea51bc6cf1f65210618e8840933f158c4cf47dd8c6628da3d8c5b309461f743ef87b08f9f021c7ee80588ecf1d9c3f887cf1e8d3bf620083cc88cb119477e503984663dba3f0c23305791ece3d987e0a06f15cc1028f82a06b1a4c2d95033806600d415e50318ade16ca7a5c37d0e8b3dfc2c8423d83d6013a033c29f0bd23d2c3a2403b80a600ec11e80669dfb118c3034edf9dbe0fd41fb8efca05f07b415e470d8e5e1c323a6c29f0ec21d32809c1e703551bbe40186ee936b241448b86b3121d1ea63d487df0ed126ce4d989b10d6626d2394d0130e5140b61518242a05713ac0d350298062011a7b8c63b1ee111263208448a04f0b74023502583ca408e06b80468fd31fa42f4502181660cec09e501f8016069280ec07918511c563db8714a03713ac2c84ba19742) (ReplayFast.packedGroup 6 0x7400f8c63052232720c5c05310360f040048849008e071414280590dea1c6c66c807d195e201c64e8171031521261ee8cc0903701bc038881b040239a41e08009100e38aa40dc07100de39a41e08009008e07140388285100e38ac0368171003e062c38d86f500b20f8443d810b23051e2e004804687830f0448880d510f51bee37d8c89023a339a37dc121023637aa34ec4c5187d0f06061828500aa014400480530d3a0f046318ba318ea336400e808700fa0f5c0498caf0dfe1bcc3c583c900b233ac1008c9d03c217240258ced072e12d61f8840e8783244443d80c3050a01541e0807100de35146c28e69003a021c04986ff0de61da425a83e102163b9225ac011001201640fc82011c5607840d2804b09d60e5c1be8e9c879308141f18058878324f40288bbb122221ec34e8c0f02b2014461383d1004a206c029911d17fa0fcc02a8bc7010e2994488887b01860a1413e83c907822124090805f130622d425a8741067a239c79d80e1046a024c61e905d0df524f6488816710f524661cf8c3892230144488807500da309a488c05100a62e8c47ec07b19b11a7616b80510012014c25c869d01b63dd44c1887b0986309c47ac06d19b121ee028805319122f4c42ac0711bbd1a7604f810b085e027c16b814702ca05640858311061a246414a82f90022460c069869d03ce45b234ec3cb077209f432a890d10aa461c0f081d9033e1b742d2863d0d3a176a42ac90d10aa250449e847912f5215647e88551146244447a897b10f60c8c12f82c9230924a67d8864892330f2c1dc82850be2188c31682930b4a246247ec47911fa24f442090be923324348c1918723124634206891908f224a28c6c051184e35147158e9d1dd613dc81b5189879201441e08053072e46242eb83a521d212cc4c184bb2317309c66c806f1cd146260289189184e35147158ee91dd613c481b518980a2102c8c48c39181e30ec5f484ef040605c40c7518980a601c46318ca3206e33aa8c3c05100a63bbc61f807119dd45b68b6804aa30b19247d88344a30701440298ee5186a01c467251818ae63cda3bdcf7d0ef545fe1b7837121d11b0e3618f52a2fb0cec024804b017a406406b81b7057945ee02580bd205d45e67b88669009d45de15b8242a2eb0b8415e51739ee2011a8b8c12720b545be14781e5034545b62ae81a4a2d701242b480469eab05c47aa468b8d16181a8b4c21b00b5459e1e285c2a2cb01fc6e641f78aea05c410085b10e6207da8b1c0370095458603a8dcca1db0f4c876515f805a3b7a8aec03122b7056403151598aba1432859d0b3081d455e3d985b28fc716c4398c7310fc5455601b8390a2a713842965151818612e40b6514f8766016a8a6c03103d2076c7c88062a2970a440d14523807a148a8a4c1d902e6068a899c5752265451e28385010c0d1ec60328f6d022e08943d8514587e20f4482988f12175450e13d83230e9945060d8913f89ba14823e6c7cd0b213e1e1ee802106f515c626e84ef0ae23e1c28f513d804e1e0a89dc0bf088d44e62f78432a26f153c7b5429982621fc2064c2c50191033e05787b6818f033c14c80c6a26b0b1c32451338d2616ba898c7ff0c953b8677f83991dc144be0e8912d9f4e192a895c411085144a685c828ca24f151c7d44efd86de3bf2033c4dd00cd449601e8403071d43a605b844887f30fe487451238d1a1a2c28451218c1e192288fc4a9067e1aa2651d11f192e328c2778ca4a23f447c27984f719f5447e66484f1198d44765d18077184d446e1ed83d1185d44661ee83d7164d16d6043801d01ce16d402c5117888e0e5276bced71d620e647754fbd89323ef266fc0af0f31028e0518cdea22b0e1476a4231836608c22cac0b50162006a2c7c58f07521652887d10d221d444e012911187b613bc1cf837ca21f2c1453e807114a14436886806f00fa2a12886ca5b00ee290a885cc0d00ee2e72884c71b220f1bd402c51058a520e5266fc62f0529301666f8c05175601dc6174cdf99be39c40388cb699bf01f40378cde817302e400d510397de13dc62551018dd217a2289c255035e144a87fc06f197d43f601290e2a13f184484f50fb8dd2202a87cc6170cf143de1ce839b1d3943d61cf839d1d2143ce2b783f10e9143c63c3876520a51a7634e82bca1df115c24050ed88a20fbc3bc40bd817a02cc02450eb8092012c0db8f4c890b3d742424f3787c63cdc02c50e9805a0e2a3d5c45719751c3e38787aaa1cf0dec3d4847ea1cb103c8538786a1c70f441bd50e1874e013a10cc3e90431437e204900ca1bb00c411d50db836214f40e950d9834606942ad87e6a1af183432250d58b76070429750d380363fcc0de82bc86530ca434a50d18a72147a034c23f025e01a23a5c45107a61d2a867c3a5006e148a363c6650d8e1a3a866c6110c95432e33182eca0b300f482c50c98cb61a52863c61505963f52862cdc70cee3732861c6c5067a16fc1234a298d620c7c1a44a258bda17c4252844705661a9a511c5b90d51269e30786b5216e19224d2c0ab0193024406449a39446269c4d285391345288e51285470a82288a512ca290a7a2892860c31d217f1aec16686491f620d2285ec4bb081d42ee262840ea1731c9439e45e78bce10ea85bcfb1068d11f61d88f5d08f942d6203813100c942ce3a48784a067))) (q (q (ReplayFast.packedGroup 6 0xa413989070b4a28dc4b482cd04d622e418d85d5113217241e48123049a1a3433f83450eb21d543ad873b101a1be4205895309a6124c23d88d511460a242ab8133109a017c10080808aaf015412382f112e223ac35a88b488f70bec2ab440b8d7e461a1e4c12310f504f610b8028824700a410b814700520f2c1dc85a50baa09cc483815712a6020e24684da805301440418123005207841378899127a2fa2014c029010604f44838fe504b222e47ec884d029a062c4b28011113206a44118f848247020c09e890700a205e409182231186097c44c41238106048c137889882872eac5ed8075185d04f60c58011061222640d4882304e63e12091c20300a2080461d40838052020c186802901060c244838123109a053442088730592098446a878b068a1d643ab873b0f5a0bf409e897102860a2c308861712d225b417286c28287241c004804b02861aac189896d0d7625a40ddc5651ee1050e047831311d6235402a805112da185c32f8848827b0bf4475805500a2198c189896d0c2e1ac4145867b011e11cc08a412380520154029812311d60cdc09e80b30f15048e01480830612241c0c588d51fda124c42c88730592098402a805306321e2c05981bb027a036c45c833f011e06bc4b881230f261aac35a86b112d23f744b641238eb21d5439d8723101a0a2c0ea88b50c2214dc355865712d1020e43980550022014c0d2878b0246020c0a1884c8107226402a805100a60f240418bcb1732046c5e043c9860a2212091c899104600440d28f850f16241c13a8123037621340a6820100a2080c5ed41bb80aa014c8104123913200440d2805100a6020c5e58b9900ea25ea041c053010601b41028ca4810708146d440298246254c028875d120e06ec0148223111a05e40cd81e503ce2354160808312d21afc30886491f3e0a22041c9530cae3ddc3e48683126e042c4b68479230500a60dd820f049a06ec0fc875d120e048c4a98147103a01441e4830d06260bf446a896d11d609e416086bd0c2e0c6432f87930eb21d543ad87570e761d3c37c87ad05120a2c1768083010219e40438023081611ec531802888f715cc0b886e10b210f260dd824d0eba241c0918953028e00241e483d704de099c439804711720b2418d81af068a1d6439181cf003e1bf21e4c1bb049a1d74483812312a60f2400f89110626042c4b68ef508f620ba488c01f049a241c4a983e3105f20bc37ec0c303f2051c186831305fa056402c88d512da23ac42086f105821af430b865f068a1bf43ac87550eae1cec3a787ad05160bb479a9070905f007c0fc8009008e1c6e0e280590dea1c6c7ab43c983f2254c02a8d611c660f8c1e4816d0216040c08b8e2d1a3a115c3e743c980aa358406180d51a3a021c00e83c90626042c378896d1c5a1bf423c8094837722644178941124206ec1028fbe837722644908123105e25043ae805300e206ec439878b01aa24444428c59206e3292490c123105e250444c875d12f606ec439891100a222145f441bb92a610344908823120e051c48888d5058209ac02288b902da0c6c1a287590eaa1fdc40681bb12da28dc4b486bf134f184489a497b80a22f9c1018c2e9283004445fc1e1034920be44c882300223e1448881a88ebb0044184889910460d6c7c288bf060e06a2091c1230612051c091890712ca22e418d82590eba014413782230336079c46a89410bb60b0435586d30d96169c1a6896d105e25c24b2c90700a2014c1338fb9044609144b885a7063e22340cd81e711aa178418982c10d5625b4514882f9fd24322091c899104601440298123180a08145fe412382461d760b3878a8e2b197c17644cf867a1aa2091c97b113209ac45c8167120e0c6c4118147105e0b2c091884d068a1d5440684cf0e2a25b40ddc1bb12e21d042abc1f111d506ee18d80550d6243240f885a70b5623ac4b2833705e206ec2ab85fb0a5d1c5616586d3146e3cc4269896912e212244d38936899f124c25484cf12e216b44b68a3712d21c4635a91868b5b1ac42d4c65b0d2d048e483882f05960c6c41181470156017c091810b09a6124c09287150eba0d12091c0ab05960c6c25c881d0d561b5436986cb069a25a44b689710eaa1d5c305865b101a1c443d689a706521a5c091867b0cf216b42d4845907be3fd24bdc2731132208c00881a506b63e124a0c8c302f2235416088a311cf0d147c98288918701447c282231131228e30486111fc225a244fc053049a096412288b8911b0144111801111030c340d3482384a6097c12e88b9120e230c439481b9f6244d232ac80d0d290f060119032831724440c58051061a0c44182881b1146223418c83c111ce227c16c86230caa194c41185d717f9208e488805103160c34182888d0782206c18c83111146239c44f862305b2194c32a805317460934113894111010f061e08911061a208c1828151111925062e58244922301440c589111876080c5f481ff12822ff2488c91103f20f2c1dc83110b4a22241e0878a92830f044a0491180a2062c488810317a525060048806927b08041028e3c91cf182c85f48b58cc61a5a08fc11f1b1d222616a862d033e0a52015c623111100a6014802b0dc9222616c865490930454239867a90370c3417c888883170f040048053103621240c581fd040232bc4038c9c9093) (ReplayFast.packedGroup 6 0x8947b050f99eb61dac39790f38ae6080c8204f6189de15cc0ff8f6100021d12801cf5b09ee400a828c56f0e892f6e0c68bdb20a239f4828810d08063ff408b836f212642ac1d290f3213234ac6b78709022639da879cdb507a239ec73c8d2b1d920094860c7870eca4442828d05100fe37ba801d0c10ed53d867b0900321454146201836f212642ac1d2810d20a1432e2618faea0a301fc828876b0fa63d846f650519bda444c6874bdb97b62ff2764c3ef0986103a5edcec917b54096018813920493b261b7909321961dac76483a50b793b26828911100023d843e58f651d92428a865d0cb219b0e941b790930b79409681282bc900308fc40050cb8fa63d84828c07f17b12b262019050831b06345a986410c7e0e5c018839307322b2403f8b02a1831f4c7a3c1ff1e8d3e765a0839b16b906360c68b5107323764580807f158d376601880530a470dbc7f9418d8a4637641cb80530062430480590ab009207140f383b30776102402d81f91dd63bb47348e2b031a05bc00d8f2f01623e7242cce351c5e35846cf88591a3943062918c269ea3101c0188f509bab08242b98dd4a15b24f43c24fd78436452a6ead0ad1fad148e1cc85231cc201fc6ea48598ade41e238ec07f1bb5063601384f710b21c740c650bf9f3e1e1284ac22903fe4252856d003208141e622c870b20f142a610d8dea8a47148c6ec50959fb2400c42c4fd789ee08242c8452388060e5c01e83910a4e148c424c7f110924162764c22520b12f6e03f8bda9bb342541f583b30806101c2048dd9215e0d9c7eb839b1cbe3b3476483db09de42a422c84511b0203f47634fd786ce399477f8efb1e0215cc1ed8fd70f9621648b48e309faf3c043a08fd701fa3bca6ecc39f1bb201fc7325095a12a0e5c85690ab215f30b41cd8c1aa15b0e5c1cf8399184242ae0188ffd22fa403284ac3970b79424e02980311fe5422e13e8281035141de029836f007a1fc482c83cd1ed612b41ca4039807242aa82ece2d1fb23bda3f0c03d0fe204ac3f050518c7e190401e8394a09701647ed837aa09308047135043846e04bc03150358172013a384d0530e121eaa78cc3f107de3c6214cd059046e08cc14c8403007a02e41d28391071e013c31f8f250c0a3cea814c0d52051380e8298fdb117137761f883ed1bb9380625d84c51c0537ee6fd84bb1c0140ce279902182e21d6a802cd0f20a637a24b8c0b920b208dc11987f108060dbc018805312e240a47f980d7212626947fac63f072902e60f481eb20b208dc11987f108060dbc86e803100a63fcc4d283950c7e06fc05c4dd9873e0e646ec4fed80623fa61d3804a9fcb368c6fd8fd982e241da6d3c2011b4d3f5e7808d8b0aea42327dfc2011c553ee61008e309f670fbc7cfc4590e913e1622885752115077e0ef8dea9b13115c2288d889eff101c01890ac9eef00c47a74f7587e2355a09ac065026a1f827b7c4071ea304dc0324f3583ca011a238c3dd0042081c8848f5088df11c42374f238062400277ac01903453b7e22484b69bd70a3c0d54ce78bda17ec2874ca5807a1fc4604c9a507292f067c89050945315ec29749a58c8202fc15e40eb81d60c524a0c51909822504207878f0f0925fe1fd9034817300c402980b90ff125ee397910692e30344814496d8166036a4b4c29103551d6e013875a8a270b242894965804a410a4a9c3df1efd1b8630986e081031aec040494187f644ca49ec3d521e524de16289a49243182c860474b87de1d2a488c3f12175223601390488dfb0b1c37e403f807e412a42cc3db111910561b5841486ff00941bf469b84f21a6a1f4c3e910b1048e16381228b5b0c7c2d648b5864a22d2483c53d228123c6200910491d70f7488d48d5858e4332461c325219501a6204806891730f847994405825210123f4c53d0fd11d161ed874506f91b463688fdc81470b5c05148a38c8225fa44fc61f1f6511de23b858c8943114425048998c5a1422446c20921292216478840e90f721ec0248f23009521ee01a80331e761fe40274873810e278242cc22100b5213606a880690930cec12148418a060692417c2e50ca5153628c854c90470ffc1e6481d87323d6a38cc7190e59206e1b890048f171884327475f86d211441fa87488ebb12a4353475ba15e0df23a0c45121151c461ce8ede8dfb048c7cf909e80830dbc0208f6e8df3197c33d447b8c2611ea24cc499019d1b862c486788d8718342a38557859e191a23dc5890cbe19e2205c2d122410f2e30586488793184440d41bb835e074209ec61705150206166860b0cbe0d243af867880530204014813d037625a41e5821d0b06014c2d0896d0612241c35d83c91812171412c826111723f4c43943cb8b061aac34285c707920c2448343c980a6091445c896d0c160b3444f831b068e1d5c3d682fd0cf2197c47541bb827a00a42c181bb0d561a144b686d70daa171c364890712a625c444f8157063e196c1a58757061a1eb487c88d4837706ec1dcc5670cd106ee00480470376012a09ec02907960ee400485a50d0a04f44b48a371fba011a09ec8991046020401483cb077216943428c09027a0c2c483413d8d6a25c43a08fd711d607c445c408180520f2c1dc8081027a16942ea85d30d12193c4b4830b120e09d4861871112e1048e3088288810300a410b83b90796)) (q (ReplayFast.packedGroup 6 0x2c6e7b08f1695c708a42ba8abb82e2204a551cabb170a1c240808aa295af0f44556c4f303f6408234fc09b0d3e0e5c1cf839914ca298461c8c1d0062149e20183910fe2149c097812b0eff40bc79d804e8ef31de43ec469f8d3e2ff23b0c3ef21791a7e04d803120d630ec56b87610d3e2b8c5ed9029200229943bf81ed20d22c6a3bfc77f074e441482c476195ae026c835803114d6112c06a8a65155a079c02583a50ec2298483447618ec22f6e1e88b1f977630dc61a885990b2414a58dcc3d1bf62fa2571c3ad07de46545f64ad78216026a556ca6514c2026c0188a6b20d2176a451c05306de100c82c87f1025e3e4486981c111460e52225c03114d6112c023836f08062b243f881d9212604bc5e04a6b81b23cd234fc3d1149e29ac34f8a6690b312ec44247c3836e07ba3bfc3d117de3104622869f9eb612ec1f788848b6f00c481480d503b207942258f910fe1121619986a888bf15bc27b82030e890ede25d845121c906f622f877e832f414c21284850ed106462128de8831b15cc0ff859282771a7c33741398f8a1fea058c7bb0f861fa204dc09b16a6026c564863d0c8206341e880b102722c6c5608b0307da04ec58f856f03222b8c7ad802709ee3df43a2878903f23b24207805b162612e41d983b70961064615c82b504862b5a09dd05b022e044c587810d01f62a6c3848aac827301fc56640b18136293403f8a528137026c734809b031a065c5ed8139016204ec2b791951c5504ee1ed90031c6902c642c813915ae385401890470162036c09d85b7032104ee70a8031208e079c05880db0276090c0de8fd690b33cbc09c8de51d162164112902a90b3044c1ed803106ce403403183eb0766045c02d810d03f203ec2b99005227a21626f2cde51bc608a47b04e8b9e5e04e456b82251d1616dc70a8190a00b40146a4501186de0e9a797c407201a00e409d81390062014c12182a5036e06f402380db1fda0dbc7975005a00a362a09cc10d1bbe04e40898ee71a8a41347724e8ba0363d8477d904d02263bca09cd0df0812429401d905b07b6404474590250272400c5744139a0b604e420490a5007600c415e919d2045409620490a50076416c0f3902505023f5a745c2251d164094815c3db1baa3d84718501b9ec23522808d09920b6045c0898d451b0a1c2477250058e123bca745cf6116b92f6e04d8c26832f3bac04dc18d17b6441c8c1809b032e36d219bc4571279065e04d8197066e3a2a7a3d0ad081d3a2e6d08df11bf715bc8ca4337832e026c1e890df044a37546d0419781360f4401883670896065c6ee8ad71bf602c4112803100a6385406d810f03220ecc1dd805b1e5e07e40b78573066d385615991769bf7089409d9011202e027c1219149055a07e47a3914095af40342dbc3b322d10cde85188130e5e1cac3c687d9081e37ec7d784950b65065e018844b07a2437c82d822501660cdc0f385b7032e036c16b81ff1d1613ac10d81aa8b6f0cdc0f3905b0062112c05990df044a00ec1e885b701b642fc27581ff1d1516de0f390df081200c4225805301ae0b5c11285b700b6068c1f3816f15ae428a2dbc22507a207e470a83e708c216dc7a3c4eb1d1715cc7a387450f9600047b290a28b6f069c00c85b7079938562b98ad7214600040b7902b0e892b5e3968f7d20090cde86f822508120e9c19b90aa8897012482383a6883f22147ad43379ec22b5a0cbc409032303dc8c340bd88ae204a04dd1a100fe0f441b380bd2346463c04d919f0322065c8c687870f0a1d947ad8e111c1e3854228893c832f0f9c07e805b03f23a2a0c8d1a920b5026e01891ab01360acc15b80b32331026e8c791ab03ce0f4401880530136089405880db021e46343c38fef0e56065c85283b30776016c0c88f2e832f027c1218573203502c6152902c8137112c8c780b107a200c4029900d00c60ecc1dd83bd077e016c7f981f90ae6469c08780f7013e026c0508f2f231a050420f819702ea1e1c19b833f1fde164c338866f0c0e159431851a781b60a8c8d38140a357102482d90a5235302cc0a080f7234f03f473c8d2b209a39da8d1c07f080e42647fe81172345001622b8004a34b13dc82851a3822604346b78e770e1234aa8cbcf6521414506203900d1ffa04ec808919720494046203900d007204ec80850bf880e3ff409d9025013e42fa0c8c1f902de428205ec031074e450405890eb21be176a058d00b05c200c402980bd07660eec02d8191013602c406d40bd806242947fe80bd028203dc80c5141a01600c4203900d228243aa8d0c03100920e9c018916aa33f42941d9840900b607e407d8e8aa33b101c09d8039205d466e7d38646a333090c0315197813e06f40d35195804e13dc1048744a327414c71b519184fa42fe14081a69d170f441b390bf1eb6009c27b8f7d0e8a1e242b78ec91d1542fe7088e151aba3b242b790bea31f0fb41f78e62a31b103c7649189898e3a0a76ec3eb07da0fbc80691051db9461e85281411ff9450601891411fee45a28c1cdef00fe39f28b6d0531e094506203813b0072446a89ac02720a944ce1da805aa23b09f414085f30c0614240d3511b83ca076415e5113844a43ca80dc1732292069c0fc901aa20f441c5fe510983f21d12883c07f17a5034612d82511325030605982bc8113034404480c0a20b) (ReplayFast.packedGroup 6 0x353410685831b2e083c1ad81e104ea08d411c80711b1e2d7c5ae800a917f35342b98a8d15163924107835b040a08342c180210e8a13ac0f088bf04ea407c2ec8173047235ca6cbc5830bb1002e79d800b100d363e0f088bf034609f41498d9703c2363a768d03f20a53b3e06180988b1b15bc2c64e499a9a3794102802107151d9e3b3837c9bcb13dc2778e3a9a9b08147248d4d00e2379401083dd1d171db4743c6f700b137967ad8e2a9a9b3924038820d1d16042c7438e031bca3532745c3dd0042392403885cd03c6042c1ad820f04ea08946f28d2f0ade414427581a502de3a2c2c986771dc93a2e8cb87ca9d0f01c477c423d81aa08f2724c2050042392464e8e8589ee0e2a724c1eb00420f741ad820f04ea17341128ced20a213ac45f816f12f642826f2c1eb01aa08f42ae8b87841e25a2106c5d7170e37941068e49073e0e5c6fd8e2b1c9700dc7a04e49872e390c01b8f411c7537965c385d71bca38541cf84ef0b9e0e5c6fd8eed006e15bc8008f831a89390e6fd83991da938560388ee89bf73ba41cd8ec49bcb175c5c38ce9073e33626c1c39703c2012c01b8aa2970f175c5c38d83040a00840388b5907152e1e2e785d71b0608145c34d978bee14225c3c021170e008403881e11e0215bc3a284eb041e06ac08582911de6380c6a44d83840a360a6c7d16f0b21363627790509b0700845c385d719d135ce79d88069a8700dc1d34d3f846a3cb2697cef71c06352a5c0c46f01d92a8e66c839919a11e3e1d291628b233cec7d0409b80421244210904a8003026c73e809b00020f747348aa31c1a13dc106803117020e5c1cf83991cf6398420190cf072239fc28a83f10ade16443e5878f20fe16c25c0c20d09ee00c401090511eb639fc3b584090e5e2e02551c001040a026c7348aa3072e0e7c5ba8e7a9547026c0008aa31a56380c73b8d2f16162c241ee802106ce41ac5c28e791cfe15bc5ed80f51add34be6978e6895472a8c04d8e69000234be03d8db4988b1fc409588a2970f15cc3c14aa381aa112a2dbc05909d6419a04dcaa31dd62e1c8358aa300020f74010820b1dce311404d8d450b6e34bc2048fff022e049c4028d849a5f38ac84a8eec8b6f2d445a9844b170a034c77688a30ade3b143a2839b072e2dd4774409b96a22d4c01885b720020e5c04d4c4595462e1c8358ee716a22d4c000820b00620f74010836709de13dc7748e2b1e7a2e142db83971dda35142b78e031dca2f6c07a8d8497b742347b14b8d9a92362c4028efa914700c4535906b06de2b2484988a2970f2a8c00080791bbd2e160188a6b20d12e0e78884f31c792e068898f6c96ff19dc79b4b7d87ea3e7a5a4cb491e012dd60188f3c96d709f40534b5989ee13bc7184b4987363b3a5a3c6250a211dc61f8877096370b4c15e4b1396222aac4028a988eb713cc3ad4aa380fa00024b2c45712c91e9601e8403072241640e088488d3f10242dec1271ffd026e1ed90031c55000604d81070002309a098c13116b62d647c843b78062018a000c09b0d3e00041cc906b076e0e5c07881091546014c01890010f4a0dbc7f985bc8f4b0f441b38ed31da23b646c18d3f09760cdc3d2818c95470e5c76b8b750b791c3e0c6870f0f551dc62b785b0876f0e5c018905b02b201221d6d0530f5206321c5c5730e89063622b8003884a11fa000c09b0d3e06341d6906b021203c40008e771cf20f441b387610f0a35bc19b8e7e800303c4001906b076e3c346c783f10452115c000400381e20424551836707a22dac8358f1900623c1c5b48d8d0ade11640ff909504523ecc85388131c6e1e143b887d90006112c535840f2062034c451849707163b42551c10920d63c0a1d6c18d021241ac7828f0b09760fbc1e8840f07a20d9c3c28f851e2506360c68aa307592ad611290f8954701a401d803120b604ac5518109076e2c3c5868f3b169e37ec0234aa3a0d600c45898b111e762d3c22580471d1238440e28b84875b042482d91711d0e045c6b98709021a34ba0c6c3ad154500060ff857307a20d9c853874910261e1c3e587630002103c6f2818c875b00ec03480310212416c09583ad076e2ad45b58b69169d0ede1f783d106ce0eda55ad0df044a042455a8f6117012ad608490df044a2e0c01d80691e76112c1e88d96875b416c09590df044a00c4835803b00d22ad41f683ad219e2d245a38b4e875b0eb48ca906b00623b745ed8ac9114629ac7b08e48956b01a401d803120d6042486f822520b604ac58d811722e20f441b38b7d16da2d3c55a81ff00092df6034803b006241ac08490df044a416c0958b1b022e45c462287090202354258dcb7f16fa2c6c5a7cf3b205e011a551c10920b645c408b812b15462e1c1e88b8d09760fbc034840f0f0e1d948b68e151c86433c5a78d43205e40a2721c3d1171a0fbc5c384bb081e1e1c3b2916d1c2a00c4835803b00d2390c56488a31e7629ac02381c51c7a2b5c7884e438062350c1d390009c2b00c401d806907022ddc6aa82bd205240040f6c1ed074d2e36018906b007601a45c68f3b057a112c0238e4b038a07b45568f1e970f00c401d8069170e3cec15e844b008e39140e281ed15ae3c6a6fdc1c5161e2c34742911b170a383a6f2c47921c52e0e7b08b829b2f3d846ea8e42988b3d846cb4bdb9ec22e225c2c0272161)))) (q (q (q (ReplayFast.packedGroup 6 0x361c5ed8ef095732e2c55c8ed317212bbe8198af915de3b4c5534ab7956e2e3c7698b888e0f080457a46f18de2420438389d180f63efa4c6c5eb0bee18ec4d147078de2420477046f18de209ac76786f1044a3ddc8408b6f0b6e4374383807b21022dbc86e8ded1b4213cc10b898d139a3dac4e7854113a217548bc4ef39fb23452767d0dd07ba2dbc8408f770de208940108ecf1c563a2e1ee80211d1644d276ecd972269268e28789a28de342043788edd00f63b861008da09dbb42047df86f19dba01ec7bb908116de1bc40e283dd1bda40cc6d04edd9eee42045b786f1038a38ac1ee90331dd11bc6378803100c63ddc5bd804f0166036c16e8e33842e09d2378cf7721022dbc2db8def07ba008402c86f11efa01ec71991351dfd1c1e6f78edd00f61c1a76ec3dd0042016437a872f1e263f6471e4ed38aea2f6a742c4a7088d2dbe1cb908107ba008486e8b6f073e3a141128e2b1f7e3a1c7764e8596de0e7c29b90591bf52dbe5b7839721020f7401090dd1d0a390c82c82251d9e01ec6f64ecf9c623c047dc8e8780b21a2e79f8fd88d031a043454e85872e3dda383c2051f7517d62fa87068dc71b8c4ee4e4d9dda3f647154b4587322d125b7c00b16dd363e6c7839f073608047124d8f9f720e648244b6f872e2dbc29b839f1b1d2dbe1cb8e4d0ba62dba726ce4d05323b5a726c3971b063b82722cf211e3e3e1478d4e41861a029a70acd551c063c126a4c4251e0933fe1008d22911b00b44464cfd83c2407c0d58807050a3b3a67dce151c9a390467d85c90baa33f40388ef31a9233fc7804d8ba0a61da47ae86ff084a1c24043818d022e454404a4cffa0a61d8c1fe8e7500e20f741b385750e9203cc22b8d8a99fb31a46798cdd19fa451467f4e419c9a39040858e7499f739342db8e4519f539267b290409a1b01c40368d0c9c2b39247268e149ceb01c40368de29c9b174c6d14e499b46174c66e807b02063232720cda30ba63374085807b19192a0e5408a830c0d368e7208da29c8b01c477f4e418b6e01c47754da38b6e33aa6cfc469096d35ce1008e449acb08046b24d4381aa013c6a18046970308046cf4b7196d613141008dac96d708046d14b598d1a0f942d248fda0c2194c30f81a690ab07ac3c74235846a2dc23f7c28316d516de2c1800b11fa083c42a87ef040a07842db8e4091fb00841ee82050fde23f45ac908691fb01ec47e47ef90aa1fbc840855d10aa1fbc10785d703d62de48428031040a002c1ee805703be06940d5905f170e036c0ba8293057602cc7bf806509b20ecc1de831105f2026c5c081149a07340c6b98d468fdf00841ee8205210e13dc715807b0ae6081401087ef09d61d123f7c85511fa002c107908503d600c4102802103be06945c380db02de02cc031822521423d943f748fd840a0084742800b1b4116de1ee80210b6e2e1a42ac85500da23f442ace4900162152724c00b1911390684084e3874e42143f89059016608dc06d916f051e0d5c0ef84e30a1217b431280eb05e20c525bdc9711fd92de613e828103452dc611c82bc9637380c6d1474184fa2c6a106c4eb16d9002e0058741041a0e5c6c18b7096973e741cf839916952dc65b88dfa8e832de4106c20d0016112c00590dd041a00841028e490e8108360f58b7b0bae353410681eb16f639040fc835b04e92dee005823303d600c4821820d0bae08147208b75208e29ac2ae80d323222dec15e4e41804215cc3a284f71c81392e7cf86ec9c9315bc0108de50e89365e3948fd89b1f37ec6c1c031208643742018ac920b240d41c882330bf23cea106c20d0d56002c2c190dd0bb11d063a0838a96e30e5c1cf8b6f9c862dc45b78403206a03643f0444ba102112c1d380d3114535ce22c881296db083c0ef46ef859e44ba106cd730dde002c6c1820d00160a6486e8b6c9b070a648358b569ae71bbc00590dd03d640a41028e031aae19dc010856f1e6d1bbe3778b79872e3ddc0054b6d9dda0e6476c4b579dce0e6476946ef80164374102802107161bbc0f1800b09d600c483590810532112c821877d01a646442aa8b5720722de45a74b5780161bbc22581e316da35340f1919101a600c48218233169e042c5ab4b6d8dde078c5b6856f07ba22fc3c687b312fe08946a64b6d8dde002c018904320d6078c1078d4d211608cc5b68f3a9a9b0d6c7fc46ef80164374102800b20d60a643be86ef1c7e3c347ad8f7d0f120f7445f8eec8ddf002c835877d00420f7482884f71c721bbc45f8e2a8ddf00841ee87870dde0162546c2b10a6922fe260840e8fab0f7445c8fdb06fd1d0627b84ef1c991c6e27b8952841b0fec106400b8faa1c6c3a0800b0b9a353238dc7d5117e2d64715820500420f7438d800b1bf60e5c8b148bf8b9a1d023eac00b073e2a34005874100e2433c55147418e823bb43a087d5001622fc6a6c3971c9637ea45fc56f040a00841ee88bf09d639d245fc7d50016078c1cb820f203e3d023a0c7410fab22fc77683dd004208143ea88bf09ee38aa45fc8bf040a00841ee8d4d09ee1f568478e870fa935360388c9c81331da437f8098951b01c467448bf80e233b23b3cf5d09051d0600580711b0511f60f1878e872700dc1c9420d8cee15bc1ee8367097a11443a0847d0f960dd42c6400b80420f74102800b09de1d9a005c8bf1c92) (ReplayFast.packedGroup 6 0xfac5df8c31188e31345e4808707a244d422c876302e23ce47d9875b03e6039a1f5c3bf01ca118410c809b09ca0faa230c031024e09ac03143eb81ca07ac05c809b04320efc83585f908c21d8c1b3868b0aea2f1c7d98c3681cb0efc2d78fff024e045c8358219013643742e9870707d62efc6188c47189a2f2404383d108b244d43b18f3901c90fae2e98707077e16bc7ff812720d6086404d84e507d51c1e1df821901360e5c6c185f887d711843b18367178e15d41f5468b8bf20d9c60d8c2d18562f142ba8b7d0ec644d22d7c4030062174c7f443bf877e403413587290e0e026c2e985af04321a2a2d7c7e107a216ba3f0c2190136309c10c809b21ba30f404d85d30baa08641f8846117a63df461f87890e1b132c20745af8432026c61343eba11a30da1dfc219013600c486e83eb0806101c386868d0ba62dec1df81e117e62f9c5e58bed07a23b242ea826b0f1a1e1403187b30f02045c2d7454d89e61532386c3bf0e0f026c10c813717d10efe04d821909ca026c10c8c270136100c20385d3043217e41df45af97de2f945e58bed17ea146426186930b5e0ebc25146f1804e42747ec468d92e2026c1cb8f770bf11a2e48c8c268bf342bc1cc839f184116de6fd839f1c85165e1e883d918510efe2308f7d0f120fac2ea83be8afb036c02341378ba6084c84083a720b208cc11b813689cb0f44613447f81362fa2230d135187110c63869040878f0fc41f78c46877f103c1df8ec9099631221dfcbdf117e2f5a1b0c9e3132215044f241df9ac61c2471b409b8136077c814897115520efa0efc1df01360efc5b785b706c20f1c21883a70fe2045c0958127114635946b9870919fd10c61e381f906c2026c1ad81df16de16dc86e81eb04ea3bac2eb823316ee11842188f1288c300c4821908516f23cea218cd7319fe451478a43c786c2077c5b785b71c290d86085809a83bf026c1df81df12e20d5e554902883bf026c1df85d3074e1fc409588a306ae3efc04d83bf0ba60e9c3f8812b06ae228c0ef82011a3d077e04d83bf0ba60e9c564840321ba00c483587f10256077c3f0836106ae41644518225024e2dbc1ee802102160f1c1008e471b16359a1e3c3f107ba0d9c100857523261dac3b18f7d0f661d243c485b3081e125471c435781360efc2e983a70fe204ac4519059044a049c83583dd06ce43741ab83c71a3a352c6a381710aea0fec68143c786ae437404d906b0ba60efc1d387f1024e2dbc1ee802106ce380c0858af51a5d0d5e04d83bf0ba60e9c86e906b0fe204ac82c88a3044a049c08b8b6f07ba00841b383571eea355c6a88d0500b215d4725435787ba0d5c78688051b290d5e1ee802106ce15d41ab8bdb00b21a2c71c43579b223b746b141df8c0a17e488b409b81361bc209acda91fb2381204dc707046e08cc1df813503f2026c0f08729026f174c0f08b79210a0e9c0ef8136813704d44e8809a826b0efc09a81e10e520d5c10981de86af04d40f08707210a0efc10985d316f208dc1198356826b026c383822521ba01ec1ee802100b21bd43978e4c81370efc04d81f9026a078439483c703bf101c01c85d3210a43741d380db03be165c2cd9076878f04d404d81f90e0e07842e98b79210a08dc11983bf06af0e9c09bcac90fe202cc0a0897b057904d61df8135013607e4383823704660efc5b78057006243742ea85d316f60f1c2038065026e0454018840700ca04dc5bd90dd00a61a3423083e5074e0dbc1e6857b0afa14bc1788395094e110424884310be618bc4d2835706290f1e5c081f907ba00841e384e516d62dc40c8837b0ed23df47ae878908fe0eac4c644e58fe2100c07f8141054e0abc6528f6b0a5e13945ac43c7970237744a0409b877e026c09ac0b91551026e1df8b6f0062026c842821316f20f1c39485d3134628a41d384030fe204d44bdc1df051e0b742cc80ea8e53174c5bd43c78136084c8428707046e08cc1df8b6f21ba014c1f285d316f617541d383c7080600e42308728878f0e9c26c83c68e530e9c06d836f05ae0f342cb81aa81371c1c1128b6f07ba008486e87290136174c5bd897b156d28a602b8114813700c420380650e0e08cc1df8b6f07ba437402983e508c21a3404d84a70ba60e9c1b7839514520f32394c707046e08cc1df8b6f21ba174c5bd82170baa08941ee83a71bda13641e38a95156e1ca489a43c78fe2100c1ee83e50d1a03fc04d8141078e0a9c1578b591ed632920c8c1911a1d2ade54a8fe51c063bca4a0c3dd1702369c1008dad1b5636744a08da48de32dbc3784aa983d60e9a383d059077e1c1c1d34aa7830a151c34d4a959636341a4c6c40f1c0226324d1ca951c062b4a4c6cdf5117e37f2383cb6f0ba61bc62db86f10b6e37ba378c07b1dd50efe5b78f770de2268c383826b16de3ddc37889a30e0e00c480090810b6e3db403183b3077e045c093898d229a0804575498d83f217cc301850f04022bdc55385a50d1a2bb43848a968e0f07e46c180312086420486e804f155208cc299898d0e0e3cec1008af2955300c4031815f04e9268e7bb86f1201609ac86e81c5006241ac8408b6f07ba00841b38063024e268c5548aef22992aa609383dd00420d9c8198afb15523b4c57849a38062018c093906b21ba2adc55c914c931b263479d85f30c06139c4d14af58aea)) (q (ReplayFast.packedGroup 6 0x2ccc85a807b1585008e1b4827f050600e40188023155e01ec5618093824e01941de80ec8047008c2ba820117b5018e031810d00c6040c0734063806202e482180630126038c02340938062410c0ed87f880c7018c01c8d3480c703a404980b9026a018c1eb81ea80c7024c0f58031017241ac01c814120b2018c08b81271d2a35d40bbc20110090506112820100463a1a09ac039026a416474741358062410c1198f3b04d6011a049c0e9012602e41c083a7026a43dc01c80310282303c0f9817700c507ce28c83810062410c86e82331e7614cc02782650402273a0bbc0310172410c01c812b0ff2013c79d815f046638cc75841418062160c10184f10a1a2734137826722b6013a09ac093007204d4609803901263a8c1eb8e1f017241ac0798d391d7a3a5c6be87f10402045c4024135870200c405c904301260e9c43d40b9817203a601c8e1a817302e4073821900723ac205cc09301ce083410c803121ba014c28681f30d160dbc3f880b90466011c4b680b305ca03a47b782150282080c09a41418a5e06fc300903a81d300c405c80470fe202cc345823308060dbc86e8053028205dc074801a82ef06fc0bb90630729083601c8eae83e700c41d3868b22fa08da0f5c039181d07a62ba87e31fb1077e101820517c504d6278836081cb221c0c2889a812700c40f580470126410c071cf3b04664572049c093043200e40718eb10406386a071c093043200e475881eb0126402c01880470f1e00e410a811300b603ec1d983cf1ffa403408b896d044a0b5c2eb855d09b6038c6e28e1b1d56131c4e0898f030a2762071ce8f1d3e35dc1b483f70009024e01c8c0f01ca081407283e301ce15bc01c809301e634d48358299006200e475680e3044a018c08b88051af1038e6bc8bdb00b20da437a872f01c5039e01c8c0f0137026c01c807b1b89039601c85d31d61038e7ec8e16813700e474e409381262edc0118be28127007c00e8d1a807300e4049908112e20e9c049803903c22e1c049855d2101024e01c810d00721a3404d90dd012629c453980e518a22fcc0188ab500c6415c86e809b012600c45f980e518a22ad47b68407188e30c47ad8f7d0f120f6c7648bdc8127026c0738be88073077c84280390fae0ecc07181591ff900e686e8135012600e40f941dfa1ba04d404980391c7d024e1cb9081201602e40f580931c620e6c712409387320e7c71340398072041c04941db83b607a40189043055e0aec8a68bc104ca453a049c0390126421406988a303c200c4821809b1fd203f45308a65169d03f60f090810062155481c4093826a11fa01cc135012600e471580e3812a077a01cc093026a00e407e81df01c6347a0efc0e50419038e01880e3080e3dbc7fe8117004a38ec6c681f900b60f9c0ef40e38ade0fc407140fd812600e409a80e501fa0836840821109c503f60728e3c807304d404a8d1f007215bc04a803107e204d407184071ede3ff408b811303bd038e1e883671c72368482690791c6e03f46b14039812a04d407280391a4502560f5900b0062011c3eb83b31ffa25b416b80e2807307ac8058031008e04d40728095080e00e406d82d71c7a038e108855d0355025609a80e51e1638f46f7904d0fae0f9c78240938136309c04d8bbb013604d407288eb077e112c1128093012a101c01c802507e243745f48c39210a444427780db0ed63df417282dd0fa61ecc3c4858d2062103c2ec86710d2212e436e4095804a30dc5e98c3921823b22049c025044a04d404d8367006207ac3c780470186117c249840700723dbc03280db17d2045c52f8a6317a630745e38093041a0df2049c08707e21dac3b187691efa1ecc79c893d0dfe1e24818877101c6117422d8093012a103c28d82e90c36132c3a9445f8ade30dc5e98ec90f1a1ecc4bf85d7187d112e09a809b0d1600c403181eb0096011c5f4896d0aba2db209ac44b020e00c486e813508be0e5c02580b903d62d241cc839f1dc5117e22f813501ca43747894135806204d41cb804b03d602e42db4135826a117e22f84e5089504d6072813507a23baa09ac44b006216bc345823720320e9c05c804712da0b5c11280e51dd6112c0188047018605e4072850d06ce43741f88d550e0e426407e842f22da35243b587631efa1cbc722878909e6103c4ff89ad2196060409a47079aaa009c38381f900b60f9c8b68d4910e6364a383cedd1e2108de01880650fe20ecc1d3805b04ca012a0a0c68b046e00c480c8141074e02cc05c80468d1700c482c8063074e40622d7c5af0ade2ad427b844b0062009c7b683b32212016a2d7c44b0b5e0f3c23045af81ca16bc11282371dd6112c01880e50d16101c7b78ffd022e35546c9870902263c12345c0e51aaa112c01881eb008e039434583b31ffa02cc07d81408d170fc402d81f90d1603f46cb916c8d173c2c1b3857502e2204c22c8d928b5f112c0188f6d09cb0ecc230c21500b5112e073844a88bf2ad4806444ba1ba07ce04d8c3c81cf039c0f983be87d7080c82843bf81ca026c61d4357804e46920f9c02708bd039e04d8c2701ca026c0188399183a100c82c8225072e0e6460e8c3b072243cc28a87310ee103962e980e5077e086404d844b17d1039601883bf01ca25c41ab900081cb0efc835821901360d9c86e80e5038a02e40f585f908c2) (ReplayFast.packedGroup 6 0x2aa62fc8c128e1f07f43f1417383b205ca08ec11d0e1d2a96090870e952b407c0254a53949a294c03f8a5c95272f54614807517492a3e2258d4500fa2eea541c07d089529de1da83c50b4929ce03d807d00e23202538c16b0db60d8a537cd8f0bf1298e24d832b0b51297e1dd91669497093c1c94a43991232bc03f8cd8941f283c521807300ee378a521ccdd00fe3232514c4bf097636ca507cdbb196a01d473747db8fb637a24ffcdb71bc201dc6454993932630a21e7c24120ea090a1e0c3cf0781132e76084cb189d27961f387d6934b274473a89a493c7008c5d484cb198d27466468e7517b105ce0b981a4872706bc37740cf893e033a1c7c523182506fe1c9838f080206fa297cfa701290106020852e939f166428449cd939a320c03d8cbe939b01b47e849c1979e303403a8b9c936f30bc03a8baa934b01d461649a38b6e2cba4c9cbff00ee2e92295c52b1323442c03e90fe8a572fdc7288071195114961ef83e3182106e60e185250a563fa20dac1b9036926361ea8f469283114425d894092f70cdc3e587e092e3414c4b2cf7d0f121d822c0c5bf04850f362c083cc92830f5c00e8399084a439a49ec409006200ec024804b077a02d48ba41b5836a006a488c1b704911bee02984091eb1047e37d8d5b023e31d2475c611213e425c3fa48a389ee13c475b44a7894e42422fdc5ed0bf61442440c54910f7061471d41ed9e4640a40f6906890e7021c01289e11f0d1dee2b9877a9047151c0c2845e869f06bc12b81d48697154c86a4297869e0a5c1a547f98d921dca3f7c6111f8e427a3f1cf891c251c3e1ec870e8b2f1ad42cb418d87b206323f0c3d5211d0eb61ec83ac8ec30f4c3b047db828e432a040c31901011ec61b490648f1f0f644b2450183f63d520bac50102e911fe16f847e88b7186c22d412787ae049a044c03301110dfe1ec837e8ae304d4565452981262d8227ac3fb0f610d5627a857085d709ec175423984720d5413a43bf83ce1e3a0bac1750a520efa3e9c1cb07b22ab2300c60122711f362dd91368a1716642854775804a362a2d8d15f0eea14642b783f70b611f0e44081a48ee716fc19e86a48ea718947cc85108e53330c0378c108e170ef412147079bca2e0a346c26b202d1a2e197833b02d916be19d82488b471abc50645978d5a1acc507458d9ca639dc2128d2a855f0abc30284468af7302c0168b9c8a47148c88145338a463ac42788be28a4713bc2798bf08a0709ac3e144e982ce0122236c46d00aa0dbc41144e587c243ba271c1fb15c5132e0118cfa890702ac8a1913088ff1b5c2ad865088bf1aec37e445d851242e40e9445b858a024414640b18c6e137405840b5816602d403243cf879e3c2425d8eee889739a45fe8071195d0f6e1ed898f04a6264a1edc25704ba26da1e7c4bd09823b921e0cf0f1dce131478143bf8af613a21decf6d0676019205dc41b017602321c6c6210ca50d8609a8b268507024c09a800b0505024e1de8071150e008c04982e980620ab4155909304860a661dd8f6c8127008c1de807d026a00c40498aab20d62c4422c8b19071a00841e8827d08123ffc08b83bf05d20a640858dd916962c3425d870921ce2a642108360877f040c58943bd94c20ece0838134871b04d459c838d15fa01f40838a54871b0864011838b94aa0a0e0388a7e825311b413f828302510df60e58aac86c303543f7435d80460002094c12901d9024e13f828301250ba60fe820115c10aee0fe8a6e853308742819012826b0a6409a807f00fa292a14cc135049a01fc03b8ac314ee0fa400042658c0617cc140827d043606a40d181e70a1107ce2d18510826b0aec132807515860aec1328075026a01c4525821915b60f5411b8ac704662af41f9881d07321da47ae8113042a04345688a93084a07cc14c83af09050aee011813485330d9c08980fb15a23b445524265826a180c2ff85f30c0a29dc03d8a43043208cc11b8a8f14f22a0c53f8399040613dc013838a846f01440a04233842207aa106cb45165907ce13f827d0ce219dc56f835d062907ae0f08b7883b70f94837414185020a0c1b7903c826b2afc09a807b14a104de30b86f8826b2bf41f4800114fa01d455f412787c20f7474f40fd840607a2074cf7922a606fc0d240e787ba165a071c3d321da1e1c3b040d387a6244205ec70b0f55026e1ef83c0812b0b3c0e84023817a008a01cc56f07ee16c43ec87db0e561dcc1c690a08047025401c8b2d0046421406988a30062410c0f08f3b01fa3fa204ac09b004600e404a80e701c6087c75840e3804600e407140e78072008c0f080e916f6420c1d987d70ba63052071c1371829025601c802303c2026c07480e3012a25c484180e718150256011809b0b0642040f58211012a138a074cb7904222952071c09b0046038c84183b30fae07aa071c0e30136008c01c8095181d039e1d987d681c70e048448023804602f601c8b2e8173080c2b984f10f9a103a031c459100a32ec1d484308047008c86e80391d65008e01c803100a6018c01185231641008e01c805300622b941b483f700463fcc7fb83bb201a08942ba817101722954087821900b62cc459c80f703f20f7c05e8aae81730894572801f04023f6439786f522320162011c03900622b9454e802314aa3fdc230402380722c9c01891190046))) (q (q (ReplayFast.packedGroup 6 0xabe30784110f75030619d80c0855b185c14442ab88220244215429b8c4220ba141c46b0961033e24f832b019e16a43cf881485031cfc39c86e70eae0a6c062427f8c460b6414a42778c1a192a065c0ad0195099630c81852252074a0eec61505161cfc3748795101610a42f2867a806b077401a80330efd0776024804b03ba3cea131c3f307e22eb2119c093164d08b6244842c840b080481941eb873225c20bec09316a105ee28a87708253058c0324029805205f40fe81eb02f6160c09441eb82fa05ec01481eb040a2c620f5c17d00ae00a410582ba82fb05f4294817b005207fc5288107026a2c120bec1eb0b06024c0be8a5a83d705ec014822d0b06024c0fd8b0482f700a40bd81eb0b06024c57482010432296a0f5c17b005214a411983b303d508ce0bd8529005208b41028a4e845b00a4101852883d7080c574417b805207e40f540298052008c0bd420d81262d020e4c53d10f505ee0bd8b5082fb087c574417b876600a41c58093026a002c5304131805a1c42087c99d13661ac435d86bd147503e625f84a0817306c422e40438e4e1ffc2ab4029808617cc15682ab0c0a00a405c8b63160a03e41248a85221e08b4039857102122d54087855f03ce2ba45938101153e10cc21289f709ee0fa4294410f855a0a842ed821f03dd03e602182e881df168435689128173010c01480930b06176c2b480f9012602e4077910f0b0604c413240ef812615bc0f38583026a04240bd80ef021d05ee5708afd0e362c32087c23703ce08340bd40f98126160c09a80f9221e04041b58a9881f300047918a9c81732cec58e80930b060a0a014c043161200a45a880930b0616f405c80f90126043c0bd802520a213ac8c8417b8126043c1ab807714f1043e03b8a7e81f3024c2c180ef80022cb205cc135072e02e4835820d055e449205cc077150d00a6584826300860ab41558281153e043c5aa80b901de09245428029164d03be5aa82ab0542014c1199029006217442b883631fe62d941a184c909b6241205cc5db01722d72014c04316c60ff411683d906ce2a7c1b0919115d200a40be85751026115c07c8ab08053072454f836100862d8c1fe822d07b20d9c5208603055a09dc13f827d137200a407789ed13de16840a0817b13f62d0429a86170cbe27e42ba8813027a146c229910086c3010c5b1822d0bfe0aac275855b01de17442ce85990d4a2d944dd89bf0d5a26f2077c3fd07b20d9c294856f211e1f2c3a48457156203bc1b0410f821e296c8878079205215c2140cb0905020dae09a807d020e2912140c1030269098e02182630d560a0458e8b05026a042c1af8b0d012615bc09a814707aa28fc13b810701e6040c5288aab1532115c45c8f83003a16d43768f37066e184c32f836d06d621943dd8757052d0a061408b508b7b2cec141c00100ee2a42140c0930b0604d4083813084c7010c2ff82ad05561a942ee858301262d8c5828b65048608a4131898b043a2ba2131c043055a0aac11485010486262c4cb8f650b421cd44ca86b104c504a60498b048173160c049828104fa07140e58ae91f4a068a021c0b9008604a429481310b7a443c1418a8514b601b42b8800b164d0a0e141857314da180c2f98a550a120e7c3c18027149e07848c845bd80460992098d10d15f601f411940b980860ab415085830b92024c8878a5b160a1024018911900f201942b881170b7a04c4558880502062a7a021c3e90a5202e4094804287c714fc4b54043846e0d8408483e307aa01dc021835d01e241ac59a8b2116622abc599857306d20fb41ce8457097642ca021c109046e014430185f30c0a2a045458a89073a14240808a7f14ea10cc2778425127228647f98043223a26b40e58a7887c708dc11986a716ba2c9c5a58f6086c304d42b88073150a08ce1ae8b26817304a41b083e3022614a45b48233046e1d7c2b980b9020237945a581350e8a009c574475f8ae608dc05c8de516961d7c3a28027152d02e61ef8b2715ca2cd459f8b2107da0e7426280b88ebf37944a943e386c204a42f043618252173c582813502122c3409a8b1516322bf408084ef153215cc4a9426580022bf2094c5c50b9a04a40f391910aba09945ba910e8253172c2e285cd07c604a41ae803120b60d840ac916a8253433c09485290ebe2a0453c8a850ae629fc1cc91948ebf14a403b80730ae204245aa83df15ed04a62948e8114fa2c0458283f3026a0f540848b0d0cee15cc1b485930f961d7c3a48b1108ae04a455543e38b8a14a42e68b1315f20f8c57b4af99626443c1ae8af89627443c57dc35d14a92be603e8afc95ef14a45828ae9164e00046ea86a7844e2a122fec4af067e02fc35385fd08992bd619380ab0e852bce61a807d1dc928a66dc8a291b6d2bc60ff820517ed2bbe03a8b9a957f008c55f836295db2bb45d98d0d18ad2bb65768b9300ea2ee2576cd0d00f63182337c66f10352bae827851095c7338c5d7807b19252b7e197826d06c52b6e02f8c8895a70b3c2a5864a95a3152c7d44acd83620752565cacb17d607ec5ff4acb83fa08047074099804a0dfc2128098958f42d41224ac39886304427b8bea957f0cc419783b6957b1fd43254ab99b7639bc03d8c02956f01b464b4ab580fe4072529ca53159a01e403d8b06939b33ec4e647e383fe1f8a556c5b71d5d) (ReplayFast.packedGroup 6 0x2744e980db10f5027651680db13fa02743ff8f970fea1eb45038a210d7e0b341888a2f0c160be450083190cbe0d1c0ff8678813b281c51086bf059a24c44969121143a0bec4c381550c9219343068537144e0c3c4d4888905aa067c047809d036a07bc12680c70e0a0a5a187c2cd0c921834513860b145e193429b85e30c5e09f43198541145618fc3e684e113ea142c28981a1015a274c50f841703e21f2c30342fb940e0b3451086bf061e26a430089d30d86289c16682fa861f281c16686bf101502de05b8a1e81b728b45108a070d7e11ec4d340b785c202dc18780da88f7281c51087ff1f2e28b435f847b02ae0a5a23dca2d059a1ffc7cb86bf02ae2192205cf970fb10f2e5108a07061e26a41648823028e0f2c4e9847b13fa1dc4516877f0d7e184451382970eb21cec3fb82892242427c0bc8a1d0a6e1504315859d08151dc6172847b13fa0f2c4e98a21140e0c3c4d48823028e154414b87590e760c4c273ca07059228bc1568185144e187c2ad84e68aa31aac35e877088f70f2c4e98a21140e0c3c4d482c91046051c2a882970eb21fdc3918601145a027c13f81790c46281c18789a90592208c23d4601a2421b0c50e8a270342028a1e5ca21140e0f2c2a8c6ab0d7a1afc5178fdd14590f2e503830f13520b244118147052e1d6439d8723079627f40c08f2702460a245138a2d0c12139c29b855103a206c451543cb813e0c3c50389a90592208c0a382970eb21fdc1e58a2d0c461c8c13f817908f7139c29b81d6879726a43618a2705f71924326860b0a8228bc51582fb0f9a1eea187c823140e051c23d8a2d061e288430083cb13f9202e8908a1d0146067c513860d0c91180635f82cd0c2224a414b43cb88f628b4503830f14421afc1668823028e0a5c3ac83110fee0f2a187c47b145a0c3c4e98823140e051c3008a2702ba262418e82cd068a1d6439d8f2713fa24841888a2e8f771eec4fa4601940e11ec51682cd1046051c40587590e76254c4c689fd0c220a2c047855f02ce05744c389891faa287424586011242142c517498d820622221f8c3f11319254e0bc819f024627f2405c2cd028e0a5c1a286ab0d760c6c51789f50abe166413585e088f711ec36a83b88f97199c500447b861e208c0a38a371442274c5038a2f0d7a0a5c3ac87570e761eb423d899f144d11ee35e8f2708f627f417c8a008ee33d4c517475fa18e254a205cf2b14550f2e1e58a2e861f208c503814704de102c5108771145a0b3435f8e810dba0c3c4fe83c90ebd1f263fb89a68ebf202c3af4771881628841378823140e051c51b8567145e1af43b887cb13fa185c14b87590e760a2c04787c9143a1346085858c8817281c20582c1059a27f42688a2c8817102c43dc30d13f9134636a8fac8817102c30b8611145e28dc516440b84de208c5038147062628bc43d86ab0daa134414b8a2d0eb21cec3fb828b011e102c4cac42f1439102e205895382ce261a43dce810d760ee45164823940e097c4e98261135209644fa887b1046254c171899492a7281c13089a904b227d412f89d310f6208c0db824d12a61fd439c899703de05e40ce819b144e27f44cec6190511265e2b38995945a1aec4c5c313145d254e5038261135209644fa825f13a621ec4a985670abe28b429b8277144d254e5038261135209644fa825f13a621ec41186ab049a0ee451686bb145e16842f0487b857e21ea411c8230eb21fdc39d8a0704b227d413089a904be274c126895305aa0b8c4fe89a71459254e4c581b703de066c4a9498b8a6e159c2af8a2d144e25c6306864692a727f44a98a2d146e159c51781ef02f20ab24a9d09f024614dc0bc81ee9047281c12c89f504c226a412f89d3028e208c170887b10cb202c4328a0090f70b0416689fd145a066c2b3850290cb097c17e89d29047281c12f89d3028e261c165880b102b0bf4500480b86320d223ecc25906360d323e5c56700551eee0f88a008f070c6c1a3477f945a27f44118a2f0efe0c4c4e9477f945a151c4fe8185059e1834144873d0e4a096c0eb40c1835a06bc06089f48ee30b0401589fc8ebf0bfc50041bb849e06ea23fc61f08fd1d260d8854303a51d1631c829f0f3e10fa05cc185017104f6162813c8e6b2a8c660472d8c321cae0c2845c8e3718dc0d98af48e2f02ac8a147118aba0e9a387c31b035e0b2483946f99d72228c70e46f1804e15cc10187828d4f089c72c467b804e14a2330c7e30e1e1f945f845ff8b563a322f2c5ff0bc919760db80c08c0b1f644bf4603947628f435d8a108107059c04145ff8bfe271c35689c48bff1ad435889e68bcb27ac4e486bb13d116f611091328b6b16541108a768b53003402545958cfe1a2440d442983f610a2294c4f31ead12b6256913a89f306cc2d5851e89bf183489344bf835e09540e844a18c26197426f85e8892b0f4c25d8451216512261338f6c88eb3f9c640445385b62b7a1d4c3a91c921c5a214c22903d1104e0e5839f15ad00e628c8229007106f61cc83d107e2009c1b382290a0215d40f484e30de21cb4397872b0a3613e47be878d0fb2438c20785b3082611d424a866103790a162ca80da813313ac0d180c3050a02621d9d17d00c90e2e0008a7286db09e418e8f4505590dae32f82ed0f561be21b0c2cd0c1e052449b82e99f2a3f5215dc2df0ca1)) (q (ReplayFast.packedGroup 6 0xf141da8373001a0eec1b780290b92165429685a5087a143c30f848704d609cc02d8f6d099611847e784a186de128426685191d1e01c465e44cd9d4e01c4665446188c225da250c36f1816305c2508b9c89970ed402d836f06e614b427084cb099a139e450853f113913861da805b06de3f345544487801a3dec24344cd8402302c1ce8c0c89970dbc70c839d1c2d121e10b83c5076a00a42ca85a506e6143c30f862d06de172429683a7090d128e450889d0a822172250c57b0aea08bc24cc519061d12267518c1300e2278a243c89110d2249c46589250a82060471d443d8ba610f223dc8670d7621e2230c9750d76242a21ec36f074e00347a0443b91f6249c35d892a88573cec02343f5831a41c40a587aa856b0f0c1fa410187860eec8bf84b68137040404d842b056910c600683bb091110ae2158ae300463a0403f807d17bd10ae038807517bd0ad6080809b1866379c03c806d1d02008c5714101876a016c10a81010b7a026c6f382b51d0200040398ce2882f122c050842e856b3aa4080c1011d020ed423041018136093403f8dd10b7a040211dc3c5077618fc15a82b90c7a09042e14131876a0c2402d4101800203c603b8c88813704c42188e81076a03c460c87d70136388a078c4311d0204c40118ccd00e23aa204dc36f02623a6c2188e81004633340168ea907da0d940848101043203c475d8d3b1d86026c6bf4131820e0dbc11d8417189e3bbc1e8842b08623a040068fe903c22fd489a81310de2314a11dc4171dde10ac2188e81001a0dbc010823b1fd2008c26581c503c201c41e88d0119ae1534653423b9dde10ac2188e81001a08ec2e48da2826310c47408eef082e313c1b78c250ec61dbc09885c918a904c60988023175d105e2188e810ba6041c21d84311d023bbc2158416887710c40118e80886310c40838c3e886301f4777442b86de3ad41cc8eda880f01bc67143cd880e014c23583cc882f3ad46d18c3e854f0a9c7ef43f798522f54549807f00462ffa1fac01705fa03b21e5c89f21b10dde1f788be832f0f640cb436d88d2451a1b5c46b228d089e72e822719950d2e28782130a110c3e1fb880e85f70b8432e42ab85b609cc7f5428d84a20b047938f930f050a2e30f85088503231435d88c084d31b14123426583ca013c7a482d70345075e8cd81d683bb39f40118cea837700a43158711085a121c2bf41b5858a18640c28549051a099439f829d0dce03120aac60f0c95032e20880cb0e0610aa0a7c60b0d721922063c32f04d20d8a060c61703020a2485c81ba816f1b5c05b82df0ca502de311861f13fa289c06380c1135202dc7b885370aa628ac0d882c30e5903061dc80b7816e1b5c50340b78c3e289c31189fd0c3a28bc16080b7055a06140aa89a8816f031c05b8f71029e1cdc3e080c11312031c05b8f710c3a28bc31189fd0582187c51385f1030a154c5158637120e06c41c0836d21d202bc50f4155818e02dc06dc5671ee1030606380b71ee214dc31189fd05820d04172861f144e17cc31d80db12da023c060814f8ace26a2060c0c104c9036e0b083ca816f031c17280db011e02dc4c4815912d902de06d808f0d56187431189fd05820d040638621143a0c7436a8a21029e0d243ac873b0f3a139c24c80b71351036e30e8a2f0c4627f416086ab0c4228740ee8621143a187451784790daa2882063c62313fa09e430f8a270c42287430e8a2f0c1217c449789870122031c35581b5140e431c06d87370e7e1ba40aa81491f021e5451089890516287c31c8411015a0aac21d843d225612841bb83f508a21ebc25141b5818e1aac31189fd130e0b143108a1d0122187451786d9144211e40ee40db858a024414090c6818f188c4fe8621143a261c048861d145e18242f880c7140e431c39b873f1f021e5417d81b501b50bee0a38155029228841878988836b0b8c4d482a70c4627f43108a1d0c3a28bc863873f0f6a1b9c39b87c10c3e289c2f880c9143e111c22484930702241c51581b513120a2c51084790d7a13320dac62313fa188450e861d145e431c39c8757058a17bc18e834504aa0d2c4fa40db818e281c4c381b505f626240a480da85f7188c4fe8621143a187451790c70e7e1e5439b8f81012218242f882fb02aa2884187c28b143e1044056843b2256124c23984d485f7188c4fe8621143a187451790c70e7e1b9c2f880c9143e0a2c51085511be5032605680c8851702fc74241b58c4627f43108a1d130e187451780c7140e431c39c8757028e036c4c4815d104628842a8829681b7188c4fe8621143a187451790c70e7e1b9c49b40c78c4627f44c382c50c422874048861f144e18745178733027a1cf439283b90aa626a4515818521b502764c5809d061a27f45168a07102a1aec84f87ff1f2e1fd43d687f30e9e117c16687ef0c2207e418c865f0f260d244758573029a0964218836a813b28b418689fd0c22027450382cd05fa0c4c5008a2f0cbe1aec06d877f144e031c3ac87570e761eb414481b50cf1036e5038313145e1aec06d87390fea269a0dac5830a6e05e4278850d144d036e17e8a01062628bc06d8a070c220b34145808f132a184450382cd0516023c4d4875f1faa261c1708a0712da262409bc14d1241036e50386bb08e604dc3e48808818f0b342a08a2b0f9a27d412a8782813b) (ReplayFast.packedGroup 6 0x159c11f81c10aa216f64c086b112f9070610b82330b6a032c2e281c08b6b08cc0dc80cb01d6160c04d837306de219c43e857b05761af42e0887110ee17142b2855b223e133c43488751076124c252861309ba21b427d8385015e1ee47c0843e846706e40658217013600341dd823310ce217c2da887d05761af443885c5223e089a2dac09b042e032c0dc82330b7a18ec2da45bd90be219c00683bb0af621e435f86b510e221fc79885c5044f01ac11340ef921e03bc48b45518d761ad42d08984846706e4065809b046622b42a885670afd154604d8551118e18f42dac0290b29154635a8567118108ce0dc80cb042e026c2a882330ace0dcc1b785b5122e00a42e28fc10b2a242c2d58b3c8467160c31e82328b6b16f435a80290b4216542da88a08b7b00a42d08595114e16d61288afe848f0cfc12345518372032c10b809b001a0eec2e28567044e01ac16a853112fa1afc35a895f223e2612298c09b0a961aec358911f13010b5604d8913121e1ab435c8917223e2412113c227045e08a4654429980be32a20dcc0cb03720c2c184823f8abe29da119c2330b2906e600c81b9005216842cc885d10ea06941838861030e088657385948373032c075821701360dcc1b7887d0b8a06e443c86ad0d7221fc43883330d4a447c335883b10c609ec31182a5057e0b7416985351042218443b88d50fe61c6c121885e8373032c1e283b50ab6058e18485a4819703ac59a8b370b2a08fc0dc8a770196227c2a640cb813603ac10b8e5902c6088453b82bf06e60dc42bd82d505c210f414c890f1192182c35686b9122e241418a89591f1a12943158901019623fa14cc6bb04be2282110c91304be22920dcc23f02c606e407585830136167414c82e305aa1184110897d12de237430884dd0a61152e35d86bd12b510f641a86bb104d088604d823f0372058c2ce829905c6118416a80eb042e39642c18221182601bc663843d12121374464890f0c2e14c627d87a30fea235221ec217013600341dd86bb0d6226047b685bf0bbd0a660b182bf037203ac2c1809b10ee15ec43e88750fce0b9426e861310c2208427d878b0f7e21ac3748fd4847f058c0068ff082c703ac59a8b370b2a16f40b185bf01d6085c72c8ea3047e093e006829882c703ac0b185bd1d4606e410b8e59166a2cdc52f8503049e2e1403f8dca849f396411fc077198d070619e901682c706e40758217013600341dd887d0382058c2bd88670ca20aec2f687f910be08fc2a84163838206e40758217166a2cdc04d800d077616f411f85bf10fe1ab4357887910e211fc0b185b500ca14aa11fcb35166e0064006885f03861fb43538cc6838306e407582171cb2026c00683bb1b960d0c43383631fd62b7c1988a5f10be01ac21e41b986e60dbc7e485310382217c0758217001a0eec3538f6d198d03ae10b853701d608fc0dc85a10b32152c1b9801906de25d44b588a10a5a3f242dd8879034a23040c1824f1c0d152e0dc802901d614dc10b85f30a8e152c31e85948db316e4296454b8b321684014809b0cba1ad4326854b10ee1b6452f85de8db30b6c00c83070352140a32ec37306de25e47e4887e8c9b0dcc1b7890b1f92219a2f9c5990052259c2a5c63f0b2906e61b7853706e603ac11f85f30a9614b42dd8531038a006400681b88a970dbc4ba85470a96259c38889248be708fc0758537042e026c2f9897508c225dc43b86ad0d720b6c4bc89570c4705a47f545f386e60dbc2f9852c8c030dcc1b789671f9221d22f9c37306de3f242dc887910fa1ab443f423f8a6e0dcc1b7823f0a620a9432b42bb90fa1ac443f423f8c7600a42ca853701d6026c4bb823f12f21ac4399890a847f03ac4bb863b005214dc10b800d077617cc485847f057616d42f687f9047d17ce3f388d90c2e026c1b8801706de0b0435e89571ee21e2c41980a712763f54048873f1a4a1b9c1a180c91296111625284448be318f4332881a88a7243c29c890881d703ac29b836f08a60e9c1f145e38a16232c156c2c10559142e4b7853b125513c61e283bb05560b6c56f85c287c713c41f1892289e314ec27844538772114a273c91b0a7624e2229c0eb0a6e0dbc229853d0a15114e29b800d10ea14e48b9887881d714dc10b809b076a00341dd859d0b3203ac2a6805b08a621f443c86ad10fe177c29585bf1ed9114e29b836f074e114a065c0910195114e2a08543124d03ae07585e3113e16642ce8217001a0eec10f823f005216fc22981e517ee2bfc728852b00f641a46d74453813600341dd84e712fa22844c0899104be1abc032890f12b6058c22944e7813600341dd81e509ce22944c2899104be1acc032891312be058c06344e7813600341dd86ad0d761ae44b18917132204a406343cf89ce2242075c53706e6143c3168ce7042e178c2cc859d0a2a03ac2df8217001a0eec1f4823f9eda14aa075c537078a00341dd85c31fa606dc281823f05b60c5417880eb079d17be493892b0d5a24c22f1c5370b7b085c2ef457f850222b22bdc47b10f915467b6843c8a9b0dcc00c90d90a27187c287450b8a860e9c49144f18a72249a266c0190fce132e44f81a2890f07c4460443d9d7e08bc66342178ba6026c10b8b37087a172459e443d86de2c8c31e863b0c7e14644ba89790d5a1ad44bb830b1215085e10b85d30136))))) (q (q (q (ReplayFast.packedGroup 6 0x387412885930b12039443a42519c3a032c333885d20c203920fcc09b0d76032c4508eb10cee080c70e40eb8136032c3388221003200340fc87c301d63dec35341f9803207e444f8fad035107e604d86bb0ce2032c45085bd0b160a0412881e11f15036e00c80db03f20c44189829906c211567cd81a886c3032c1898311013600341dd845502c6228444386bf0d6a225c4538f310d8e430c41e806b0c4e220c4498361104a059c2ca4455862644ca14cc1f901960c4c00c831101b6026c0d18753053200640d186c085332284443885d11360b3435a861101ca151c453828921861cf44418725097d07e606d82210196026c2a8897d1d620a642da8703041e21f40fc817900320c3417e821b0f86237447b852509d6048c18c858f0e6e1f443a78f5d04c239545fb848109ca1152381c17912fa0b341b9836f033606747e088dd12de118430885390db3137427f87bf0ca71ba414445b5813625f435a8985019622942b1858b0502078412781f111ee03ec2f9458b867a16fc3464563914a05e404d897d0d6a261431e82cd0c660884014855112be032c1b9801906e221f40d281a304b618b4284881b1f1a14dc2a7865911ee118413d83190362074438f87230e9e1d0c3ac82ed03e20d142bf81190b7e447c42b429981960ed414c84fb8b16229226ac2031c0d0a6604d897d0d6a26142a8895f001a0eec0ef826f05320cf42df81b7223e019412442998136077c137897d0d6a26142a8895f001a0eec14084d502ba3db442b825905311356183859510ae12a426a41df813625f435a89850aa2257c06581df106e059c18384fb0502165442b833f016612a40a244fb84ce13ea183c00d077601947b685bf223d077e061800d008d036e0ef8563061a036c46e86d905c60c1c329455981220e146984307802e18844a18559106e3904183455985c60dc41b7865721d215ac2ac894f125616d44bb46d991ba032c333896f10fa061470d468f8c4210b2333c3730ccd036e0658373001a036c44f861f0f5e142206dc019002e418446e81a705c60e344a180db106e029c18345638032158c34781a91f5a0692347c0190795199e30f85108b2709fc08681628ac7077c45280cb0d81077e065801906e21874347866706220c4c36c85630352077c2c988d712aa226c51b86d102c621d4418810d030210cc68d80911271164e1888313003218742b181a9076a164c2c588868b270c4418980190c3a158c0d482c10c323ac4360888b146e21740728e1d05120f7c2b987370b261d3c3e888c31eba43ba360c3b50b17016c0b1456386e6142428885631de9077e30e80cb0d1e199418888df0626229c00c864301360dcc36088191d6228dc3d390d910fe077c288818101f625cc6af8e1d0b1643ba36cc61d01961a3c00c83130cca026c1da86b7114e3ac451b90d900b6077a2cac14d15b512161b983710c7611fe0148680860f024469a416383be058a0f1c1e31de9089e0068048844304c41848227090a032c110830708fe026c12788a10616229435688a709f716fc2ee4485801a0eec7b68227044214ac23fc537001a0eec13682731eda00340258397139a2702183c221001a15942b3804a844f0884113863b0aca00a41a98034844f032c758809b061244cc113424f95e23ac2113c35b06120c2c0b48af11142229435c88968443032c39985e106120c147588131001a0eec13682731eda03ac77a81df1142217444d85471f9d085e254895882c730541008e2082530dcc1b786d881df21f4495896f11022372075c3730032143428482930345032e3d580cb01d61c0c09889908197032c07785c501d6085c094824f065e403c56f41298136058c09481c1838208844b186ad12bd088635986b9130907064be89810d5e256a094c00d077604a20b1c00d216a1212065c02901d6032c0e285a10b321d7c18380e5044103be014863b0b2a03ac23f83c5076a058a075c0cb03821cac48782cf0c66026c3bf80ef0f5603ac10b85830b4216742e2891312120b5435c860b1086241411387050ee6133c485866b094a06c426e88e1120213ec13d8756844f00341dd822711591cae3d5877f0382032c07585a10b3a154c4898909121606c439587b5861a2322395c2c30c2e1caa3d7c561105e01323d5c0cb0f3b07143cac00d06de3fa23bfc7030382032c3b8c25d111d1d7e00c88408eaf0c8c3de80af0e8d1c161b9836f0b763ca2072c0e50302060c46b4703842e394a353c55d0ab610ea0e0c2170382394a311c623130a1adc4af46238d7a1ac44b145f386723ed22a8c6bd0d7e25f2119c54b12fa1afc4af41c184c2032a0dcc8710d6e430c43f40cb8382032c31d8f5305421652065c1c10466430c04d858301d6032c0dc855103820dcc119836f0b8a3ca42f988790ad2249c4ba80290b2a0dbc3208b23070a2532092c05d024917ce16686b512e625e430684dd09f61e8c55e45518b3207020dcc1c10372032c07588670ace243c2c1837306e20dbc2cc85691f82242447d890b0c1a137427d87a30fea154441390e9120216d61c28e908aa30b4413b422d8c4e08b20e0c2330372032c075858301360dcc1b785b5047e159c2e2855f0ad23f0421d84610382243c077890912260b54267861309ba1ae4421849309f624143dc84a51f0224041c280af087d070604d80cb0b6a) (q (ReplayFast.packedGroup 6 0x36c07081df0232032c15a853702f20064119848b01be15ec0d382c90a9e11840d880ff0d76068634d88dc81ff236c49f897d0c2a117206fc53706e60dbc2af8fc108c2037c3df87a30dd21fd407f88db055a25f207fc6bb11aa237206fc0df0d76250c4b784dd0c1e13fa06fc96b12fa184c06f40cb8232077c070817901b6001c11080cb01360dcc0d085090bda189415d88db12fa16f416082ad02521dcc39e846105021c94176857b033a22840f888f3067203fc17842ed836609540e742bb8196026c0ef822103420dcc284862501b617b430480e102f21aec35a85b5130a067409487730af6118414082610a820e4a0d0c0e1023200640d381a9019609bc2f0411981c2032c00c81a102321f0c0e8c373113104660d080e1052604620d0c0cb0136077c06d83111d6203840cf819b0b6a1aec4b585891141046629b80cb0136077c11080db06223ac4070817906e60dc42bd82c9057606842a7856308c21aec3398637036216f44508f8d04b623cc0e8827b06321c7c391874f0e861d640f882ed068a15fc08c85bf0a62214a15dc0190f8509fe1b9861f0ab614220efc3b901c2032c1b980190f86187c07585088313006426581a881c3001c0708189022209fa0c4c0e101b6032c04d83b503121aec188830d09f5062607080070196044c18681631141038606d80070442032c04d80e103120aec1198eb103be25f446d85bd0b122284183810b02260d8423d81851b362adc5f141df8312038427582bb000e026c06d8233091618c411080cb06e60dc435d86b5130a3e34089831503be0d8613782228577026c06d8189000e0ad6246828b054318f414cc37306e211fa145c28b12c61ad44ad428b8d7e1adc4c041f990e21afc43c418983f2062210dc8710d6e21fa0fcc63b000e0dcc1b8868105423d4a0c4c0e109d6036c0c488dd058218640c1892b077221f407781850a92154c36c8976831306240e2800d0306012a0c4c0e10c26036c04d86bd000e11cc0658eb10ce60ee44308871057609e4245825110d621b431c8411084e1e443cb86eb0dd213b415640e181b6001c11080cb01360dcc00b836f031203840fc866712de235c43a86bd0d6225544b98fc10ace122c0c1825112ce3dc449c8923129220c4053855883f315ec0f1896f0d7625aa0f1c55f0a1906261b9848d090a2d1c0bfc9550d7e25aa070c0db013603844b786bb12d6060c0bf892283070dbc2b283a682ff07140068f7a81c30714065800d22b2012a06dc2210196026c1b980db01c214442fd850d0cce18943168537121e244c46486ad0abe0b1c46a891710ce1fec3b98725069e22b2070c0070442026c1b98371121200a40708913091a24140bf8867146e243c35989170c7a1a020bfc2211212038448980cb1d6200a406d800706e60dc4189817f0d02039457340e181963ac406d800704421624447818301c2219a0c1c0db000e032c1378113044503867588589111e042c08984811b362f8c0368c97086201e470340db8032036c3e182211212032c758817f11921864070890f01d619a20bfc311061a244c2c4888e81c324240bc837300320dbc46481a702463f0439e890b0f7a14e406fc4dd09fd036e0bc82210196026c06d8313061a083c0ce89131192219c30b82c305121ce43fa85e10d4e03ac569890e81b7001c08980ff0442032c04d8373111e036c48980df0526067c2848867049e093429b81791d6203ac2a78675121e242c0d886ee81bf244c04d8019062a068c44f890f0d5a17cc48b40db82260dcc891831103c6093a003c2210032036c003891306220c4c06f84550345037e11080071226032c18986c1111d001e11080cb013607e4003850d12121be433b8eb0800f026c06581f906c2088400386671212159c433818503060a2a003c09b019607e41b0829904420dcc1b2836f121e1ab475889170cee086c7e085690abe242c47d8909070a0e0c1c385890b0a161c480888f0bfa0c3417e82b5108623244708d7b031205fc06f80e1000d086e110809b121e1ae448286ad122e032c3388eb108f6120448486a70a9e086c48544818b120614145c7b5111d086e1cb822101960dc41b78515070a15b448085fb1f8907e604d80cb053219c4110837300320dc41b781f9121e18cc356860b0d72245c482821b0a6e079c3e1847b0d4e14142a782cf1f1a242c47081b1070a240425285fd1e4a210c24188268437026c065867104423ac433b890f0d5a245c75b8129121615042bd81e10bc107e6065837301d60a2c00c83b90f8503ae00c855b0ace1f0a06dc09b0196036c075830d090207e41078f8b06864314081821b00323ac433b8c111a6e40dc27581a70ace1782240c0eb0136032c35d86710a963ac433b84811f1610c4133821519860a04608805f00da214c0ae90c48903026c06586711d6219dc35d85bd0a960d0c8628107060e1ca21b0ce210cee387214cc36f1d3219dc749425186e20dbc22241f98196199c04d86b10d7a19c41b8836f1d6219dc7498e1d077207e437c85530aca09440c282bb10e221dc4348385088a21b2128c37106de234c46f88d911960e1422288ce83f30dbc749837112aa25cc0fc85530aca259c4918385088a25220fcc00d22e503ae04d80cb01d607e433382511d62159c33b8e1d1146080c44d42518196199c04d8eb10cee) (ReplayFast.packedGroup 6 0x134348836f10fa03bc38885ef009a25f43088ad30ff61c941638749030222940338309122503be4bb887d12fa150446e8611058e25bc0c2912d21b501360778fcb028a01344b780ef05be001c4958375071a250a026c14501de0b7c348809b078a0eec1b786af023225540c18923009a05ac7b88adf22fe154c45d85c31292259c2d583851db101360c1800d0e66159c026411981de3f2c04d86af01de0b7c08c823305c60e3449a42e381de0b7c348801906de0ad483088cd057605ac7b88adf077245fc47e855314be22c44358933127616ac0c283851c510aee00683b9009908ce48f82b51235046604d86af01de18d4003837106de0dd448f87330aa6159c49288690362418446582790586061408c891d089245fc25380a91052211422d832b1e8904660c282c3000e0dd4309865b0822194c26e86350bd209e413d88cb05e6238a077c69100ce001c04d8119056a23fc075c14503062424070c37511f5019e003809b0682019c34886b1023203840c182b5028a24ac4a1837512dd019e1a0809b00ce2614075897d01de25bc11985370a7204a4230423380ce261404d80eb068225f416680ef12de183411982770f821fcc325423380ce261404d80eb04660d044be82cd01de25bc15d843b04a2253c3068633223e426c42b88f7063a09ec05782d90e9a44c216cc09b06e60dbc0d681c90a6a15ec23085690366177c135857e857725f404d837106de15140aa87f30ffe1f047c08277223e215c84d88f7057611144a742bb8c6602bc8a1827f81360dcc1b781ad0a6a11840d983850afe10fc24984ce84ef169c2df85b90afe11840d9851e82ab151413b40ef81360d040758067130a08cc4be82cd01de05542d442558a9e04a20e4c1b1035e1184382857e82ab026c1b9836f1f8211840aa81b30b1615fa0aac97d013610ec1b9836f1f8211842af81550a7e06861b7917f04a905564be809b08760dcc1b78fc108c214fc2af8633106e06844a181550ffe072412ad115129d07261b784a50bfa256442b871711ed06862af83730c56143c0bc819f034103be1b7871081d705140338985044225dc4b7800701de159c2b2887d12560dd4075894281df019c4c2822112ee1f9c077892b0ad623744b7801910fa069c0e440ef8fce25bc0038019072e0dd44a186211fc2069c07742218aa604a2092c5650f1503ae14d8837059603ac83088dc81d714f4059c1b10e5902c631080eb0fcd019e04d837306de1af405980b100ce188c2e08773028a255c2f689551fc221c413f82c9036214f42b2891f04421cb446980eb85b20294075829480cf02c40598007056a05140c1870505da094419e85bf0ee6447c35485ed0cb219ac249882f1fc2019c0a4831d04aa21ac49d882b12660494472425586ea21d44b38831129223b4092c2c9036202b41c2827b0e89019e434891b124620a448e88e3124a0b240d88615015a18e4208827b0632019a058c0b3000e049415d82b5061a02c40c1814505d902c60038251042e447c14085ed0cb220bc0c181450b4e0954434891b1246247447185b90c2a104413d80b1124909562dc833906ea22ec43a89671062252447682550c6e150c1714339916221ac49d882b09ce24cc47282550c6e0b8e05682e2861b001c44f856b05da0a042f68fe085db24c44b9837512890aee04d86bd06de188c45b85fd128e0ee404d862310e209fc16481af04aa14dc2a9855b0aca255c4aa891f070a44fc3e3872703a90496059809b0d7a049431188b710960ee443882ed04ff0aec4aa814584fe0512176c2550136188c1b983710a6e154c2b28957123e18dc110829b0c4220b47c680ab11d20b8e13d870e857713ac43880190fce04a40d388d30392255a0a2c89f0ab61532092c0b3030604940a2427f8b3a09fa15ac37109161a3a0a2c00d028a012c00683bb00d6001c44f82e3071a05242ca82b191760dd44584149909e0dd44234145801a0eec03588af0b2a2112092c0b30306003427440dd86e60dbc4928fc110d102ce04d86bb001a0eec07080b310a60374479866b0ee601ac1a0857f01c20ce433582f101e6165206ec0b3013603841a086bb01ba10f409282c9058215ec46d830d1142162c0f8857e824b026c0a4827b10a6051409288a104ce00341dd828b80ca0912092c09b01c208cc26784a5129a02bc1a0836f06e617042308125063a162c2bd81b104b61b943ac814d06890516119816710a60d0400683bb02890526119816710a603841a0800d077616fc0a2c57f00d6165206ec27b0682026c35d823301c204940598853063a0b2c05580dd0dca04fc2dc85bf08c206cc2bf413f835a026c1b9836f0a6a11840d981b10afe15ec19e868c824b026c1b9836f0c6e18e4230894d0b7214d425282b10d51037604d86bb0166214c055814905960c7407087130eb20d1412680dd0b7e133c1228493024903761a082590afd02ce04d80e104660d0435d836f067e05742988217095217f451185bf11e6253423087dd0afe27c413d81b3016620d416580ad0dca1d4438a80dd060e04fa059c09b04660384254833f01660c1c0a24281867e1d72110c007126a156c1ba895483bf18bc21941198c46245c48986af120903fe14589b481c316f435d86b51309037e31e86650052206a06dc62706e210b2065d17f1201001e04d8221000e))) (q (q (ReplayFast.packedGroup 6 0xaea048c1af036222f2009c04d00ce001c48b809f1192004c0a28221014e24244858827058a02441ba853b11fe18847f080b310cd02460338013015624140538827013e0f0c1da88fb024a12440a980908157004c03380a5856a23fc07580068027026c0338059121e1ae448284d900ce026c48786b9120a027c46482c70c2e09e4026891700b2124c25284a91202210c05780ab11c2197c0528827015a10ec00987b711fe122c26d401380ce243c1638633009a245c31e800707860dc4009879b0f421e7c39c91430ffa048c7ea82d911aa13cc47f81bb121102b6033890f04f20b1c05588e1015e18cc04d80ad0f421e7c8a187fd0392235429b853f0c9902b6033890f015e18cc0268917000e10fc1c2839b1216120c2dc827e815702bc033890f0c66026c026891706e60dc43358f8d21361dcc2d385b90afe118419381b30e8e0a7c3e2879f21a21edc484862b11fd0296033804d122e026c48786b9120a129448084a9108602bc249809f11920b1c3198279082e23fc3db87990f361e8429b82af228604a428b8460813f019c04d9061121e182c35c890500ce026c026891706de029447f809f0876094448080ab0bda18b41408909108602bc1d38067121e026c02689170a6e15a42bd82cf0c961e643f984930f8209dc35140ab921e10ec12889010c6609f431e837306e2206c7c6865911c209ec80885370d4e15a42aa89090af6118426e82cf055e2af204fc067014a23fc0038373072e0dd404f89090c5a143c0cf85a8814b0dc4052848b03bd027e033890f013609f402689170c7a001c1b9837106ea242412a862d0abe118440d8f8d0af623841678ad30ff61c940558827013e0b5c14a81790e9102ae04d855f0af60724033890f059e14dc319848303a6210c0bc82d50b8a17ea02cc06700b202b40a28909000e02ac3f380b10aca038447f40ab80ce02b402c80ab120a029c0a388c901720242053c1451212001c172829b11fe0dd447d85650cad02464648017104e031447f80a708f202446a740c5828a24241b88621024a10cc7f088fb011e06d443340b980ce016405680ab028a2424309804d122e088448583c3076a124414d8621024a209c7f088fb058a219c2a180b8815701340338059122e02b41288901056a23fc0b388270c2a051c83088c9058a0ba4064405982d2042c18480ad06b644cc0a28a77000e00341dd816502b60c1408180650312198444b88871136209441e861701560314449809108f20dd41b78ac307ba008402c86ed0ede3ef463283f91a8103161b88621086502b6056835b0136031435c8067120a057403380c501361ae448280ef104e04f4470827b05a2013448b80ad049a18cc0a3884301560c8c0aa813f064602ac13d82d10c660a7c37382d1019905562d385bf0b7215fc230805f046104f60268067122e026c0a3866b12b2426c10b8773092612942dc88430afe240423080ab064e06cc09e40ef8136031435c806702ce2412056c09b018a1ae40a3804d00ce03bc48b8905015a19ac4ac909b042e1dcc24984a50b72210c2bf890108c20c9c05781b3027a059c413413d8c660b4406687011f02179c3a140ad8136031435c806701de241402689170c66051c1b788e104f604f416a85fd02c216fc2dc8901104e15fc23080ad05a20c840d98ffb053d04f603380ef11c2026c06286b9120a051c4218167104e02ac1688633027a1c04066413d81560c8c13d804d00ce245c04d8743027e16fc2dc857f0e361182077c09b018a1ae400683bb05ee05a40e0815b00ca3eac47488b703e20c2444b40c5809a019c4878981018a03bc18188a105e623cc00681f1118216fc56384ce81df019c1ad890e818b019c487835b00ce243c46d8617018a03bc41a82c5027a3f54144808f127e05e41e283b506e204c4184810b114210cc330862b0b4903be0338165121d0316033890f018a059441a40c5809a26041b780c5015602b442985fd1299031639f86e711b60b140a380c5011e024449f810b085d0136033809b0d2201340e080ef0d5a243c0aa816905ee0c2404d86ad11e605ac15388db064a185c13c865b0c6a0dc41b788a104662304197870515be25d415282bf05b60b740d0824310f220d439b85a70362203434c8743092602b4226894c8467026c35688a103e223ca0d0c2bf05b60a240c0887882d709c41368487114105560268067013603bc356890f0d220704169816915be0bcc04d86ad11e6230418181f1114103be0338913060a03ba08cc3710fbd03be026897d00ce244c04d869103820dcc1b788dd058e03bc16d8fc112ee046429b855f0ad225bc2f781550fe61f0427c88c502d2031a08cc09b009a1a441b9836f01de3f044bb897d001a404408c40ef8f2a21f4026897d11ba184416380671226026c348853701de25bc0c2816b0aaa25dc26e90db0e3e1c843e087a309f21fa427e88c50b4e160c13685dc82d721f44b7853712fa0b1c2f7856d02aa1c143fd88c50e4a0d3a077c0ef1286013404d869103820dc4315848b085903be026897d000e0dcc006836f01de3f040b58711009505ae1b9836f1f8221f446e801912de069c1ba8547030a24ac2aa8e3a81df001c1b7897701de05ac4b78375125615a41d3416b809a25f404d8691001a0dbc388855f023317bc29f81a1009103be4bb88dd0136) (ReplayFast.packedGroup 6 0x103427b8ecc825314dc03386ab03ce159c2e880c70c8e1fcc40680170196039404e82590b9604a409e824b026e20fa09ec245118d04a604e80cb01ca096403385cb002e16b4122883f093e0384459411f80ce172c2b48245115d027606580e503ce019c2e585d10d56157c2b385690a6e071400b811f01ba24ac49389230c6e031c16684dd0c8e1fcc3ff8f970252055c0a68151123e211441486cb082e04f4077809d123601d448e865b082229ec375413d9ca213dc7384129859a050c3ec8317122222ba08fc01706de398406580e503ce019c2e585d10d56159c29b837306de3f0400b811f12ee25d406382cd0c8e1ffc7cb8129048a22f2094c975059a019c3558782823f005c08f838500ce1aac2af85670a6e04a418d813d00be03bc429813f02870b341a687590fee191c305860d12dd04fe0a6815122fe207a09ec31b0d5625344a789490c160b3432387f30ffe1f047cb84f9069a25440ab86cb128d04a603385cb0d56159c29b801701c225344a788b30c160b340db82490c8e0c5c85b41259f620d32072c0670ba2157c2b4837306de3f0400b8909121623ec0728125070a0384480412586de393c27b8e66823f32a41cc8cac81df0dc41b7901481cb15a447d837306de3f0448580670ba200a400b8371001a0eec072800100ca0ef40758385202a2402075c00d06de2c8c8bd40e58abe24241b9836f1f82242c26e856911f6159c48780670b961aac29b801701c224041c290d70fe61f047c0851d0a4208ac0d6829d115a10fc12582490676245c24f884281c300348bf916a8197079c03385d10ad20dcc1b78fc10052005c00680e501c2242c47d80eb22d603bc1c280ca81df326403b8e2481cb00341dd800100ca0ef4573917a81c303840f380670b96174435585670ad2005c072892701d60964076c245118103ae1b78e0b1c120e6470340e58ace031c29b82cd0c8e1ffc7cb87fb0f7a117c2af856906e60dbc7e0800d0056091445488bd117622bc26e84ff06ea22c4051804881c3079c03385cb0ba21aac2af85670a6e0dcc1b78fc1002e25dc4be896f09ba0b3430686470ff61ffc3de8f9709fe00040158245118900ae12c87d91c1601d464a4017802e09cc03385d7002e078400b827300ce17542e783b504de016c13583bb001a3db40158e3b03c603841cb84891b46009c626838f07d6312a070c3b500b60dbc07085b709c1038649184891b46148a033c0670026244a026c013009a2612015c3b5002e09bc02d826b077600347b6827306e60dbc7e081c52022012401583cf01c2078c2ea809b000e29bc21d40e180560f141da85a507c60384230809a80570f141da802b0b4a038403380a681c30dbc0708923113629bc0b140e186de14cc651807101c216dc87b8e8e81c3173c06e8da30941033675f81e11bc903264d289d119ba01ec5d440c786e61824309860b0a2225aa00bc0170026175c3ca40a986320d1a04acbd300ea2e8a015c3730a25005e1b9836f10fa02a44b780c7019200ac71d853d12ee14b42e7801680570324054896f012a25f443e818500562372064c09512fa15942d440c7803202a410781a4815302544be83730c3e02a4063834b0a12175426640c7815202544be800d0ac23cf2054c09512fa187c1b9800d0a1e1584025409590fa031c04a80a9118a06bc355824d06e60dbc2e785d50bae454c284850d12ee18240bc85410a5e155a054c095018e00642ea82670bae07440d1850c812b019c489826d00ce244c0268985066618f4063887d059e18cc1268373003200344628017035e426c35288f70bda09ec1908aeb04e209540bc8ef5038625dc3a0854101523d0c04a40c790fa09344b780c7118a06bc26f40c790fa031c0d8870512ed031e4b7887d0a8e031c35586c30ff61c94167824d03a9031e033826d1225031619e858081831b2c18340b9873e1bc205bc037037d02ce3578a628163183c56940ad883212b2009c6710025027e1ec8ed0811315bc1aa406b87b2439a02cc01d16fd005e0098067122609cc2e687948027026c006836f00b2004c04f801703820aac05882dd1fd601ac2e68fe880d7004c04d809f002e070402c80b105ba2b7c035909b01121ae447480ab8156225a044c09b013e005c0098059038202c416e8feb02d623ca035c3090025005e009805901620b7426c801704e23fac53883310201005e009805901620b7456f801706de01140068019074e15540e181310a6e2afc26c871106e243a40148397009a001c0d28a77016618f41998feb09520af42e68cfb01121a942f68295015a2fa427b806a816725cc453858900d63012058c017001a0dbc8b583a680d733ec0a140178026016402683c306e200341dd801706de16a416d82730556031c153836306620cb442d806b01da3b7c08f40af81ca21d4430818710b902b645d88751136235c16180c0815707c445b409f80260164026809f01563f2c05b40ab801a0aac7e5804a813f004c02c800d072e027c05582ab009502ae0a280290c76004c0268007078a0f0c17688df0c420bcc337409f872e004c16f805915be05140268007013e10841ba82ed11763fac155822104e221d44b3889b0586150c060409f872e004c16f805915be05140268007013e0a6c176893911623fac155822104e221ac49d8893058614f4060409f872e)) (q (ReplayFast.packedGroup 6 0xdc42e8855d1212061446487df092223fc23c84111e0a3aac5b3808923290246033860b0c66004c006804722fe0134355804b072e0dbc25c86db0d961c441d385370ba2172c2aa809101520b3c2ab87f30ff61fd43e0872504c2245c48089091216097432d84dd0fd2436c0c288c9023223fc1578b2b06ae2dca054c0670c1601343558013001a012c1cb801706ca21dc436886710fe0964166865b063e217c32387f3101a16b434a8245093a0d7475883f101650246033860b009a1aac009809110ce21fc43a82cd0cb6191c3fa87ff0f5a3e5c37080a910ba0bf4431409180ce182c02686ab002e0b3c2ab87fb0e4a07540d6809080cf01343558013001a012c1b7887d00ce1b5436d897d12260e9c38882cf04c214dc2aa80e501c1019e009800d008e03bc06a887d00ce244c13080c300960e5c00b83c3076a34ac72981010922042407a842117fa21cc6b74101885e16344a140ef92be019c4898157002621f413080171b69019e4af801310fa013435586cd0dae26144be80ef060a23744d387f30fea203439c88b5024623dc0c082f511490136009800d008e005c033804d05ba05947f540b38c6e0dbc7478b250a3610e437540358d561c14485889d0d9a1b5c4bc89750c16155c3f9880d0166214401a88b505ea23ba01ac493092e00d44a540ef8926126c24b8857006a253a075c95b072622da048c0a3012103963fd89770e4a2b3206ec00117ed033e0109086818f0dbc009800d1fd1031644386fd1141028e00683bb014502fe039806f17a100ae5fd806d1b65004e063801312560dcc1b78fc112ee00ac00680bf070a253c8bf8048817f24ac1b78ed50a1614fc4cf897c806b0dc41b780bf0899004e015836f074e031401a8691002600ac1b9836f1f82071400b83b5001a033c15482b90c7607bc36e804901ba032c0ce805b02ce294a06ec36f162e2d345af8b37073201fc072816115b1033e0158035018a005c06780eb01b903b61d98f6c81d70dbc55640dd80520dcc1b78fc1038a003406e88fb01d6012417d80e481d71a441e283bb0b8622bc12c85fe81cb1a441b8800d0776019408088451e4a247424f8efb1d1201dc67b40cf805200ac01a81c5002e00341dd80cf01ba03942d385ab115e089c17d828a81cb00340248035018a005c1b9836f1f8200ac06788fb063e004c35590c910221ce434883c5001a0eec17080e501d63db42e188af197239cc02f8075108a05646df40eb902e3e5c00986ab00520bec422814d052d03960e280dd04be096444888af0a0605e40ce819b0bc5033e87b836f0b6e0dbc87a8e8e818b031c0068017009200a41dd80c502623f0c032815f14a60bea062c0c7001a005c01580350d2201241b9836f1f8207141e283bb1eda170c2ed80cf1e9a087c29585b70b06004c36b865b0d56037449388af0c16031484b8810819f005c01580350d220dcc1b78fc107760f142e185db001a3db406380130db61b5c0e283c3076a0764098852b06be283c065850f0b3a18ac1e7849114de2b2c48f84791235032e1f18601124a15144ba40c58b560ca201ac013005607141b780350dae1b6c366898112c619741d380e5126100d6062801300560dcc1b78fc1038a005c0658147019e1b24365824b013a011401a864d121e23ec29f8a0e806b055c4ab895b006a247a067c147038a245c32e815702a2283c4b188390daa260429f80451261032e062802b06de0714065865d074e005c006836f126201248bf85b712a20e147278cbd00ee3a3a065c02b06de0e9c12580130d961b24015837306de3f0400b800d0092004c35580cb019e25d448588bd12ae0b343ec8fb1029d033e067890f120a039629f840d1dd1033e1b7803512b6230420682590b6e394201ac36f0a7e399412c88b722fe00d445940cb80261aac47d88af124e096418d82cd0c164612062c02b0052005c00683bb1eda06dc06380c5077600340328f6d06de24c402489a305f5031e0159010813b02740a88153120902764138157105900d629f840d070a3b2a015c02b061200ac00b823f013a3f0c2af856906e60dbc7e080350bba1b6c36683b500b600342958c051e7a1f8c448889b113a229c441889709ee16ac2068e34806b00ac7e1856906e60dbc7e08029002e0f141dd85cb0476170c27883330069027600683bb1eda0ef480b85cb0002001a015c55f0ace14dc00b83b5001a0eec03386ab0ba2172c0f3809d00b6198444d88a1111e183416686470ffe3e5c01581b701471c2c122402b876a016c00683bb1eda220c2958c0509ee00aa04ec0670b96005c00683bb013a3db41de9016813b027406580e503ce019c2e586ab0ace005c1b8836f04b2031c16082cd0596236c4be88c1106a028c0db824b049204dc080893f13020acc429844d019e2532070c97d12e225ba063c09d0196039412c80670b96159c00b80ed013a032c072825900ce172c355855f0a6e005c063896f118a18340db824b04920cd409b8647130a0c5c47b88570fe60384331880d129e127c34b40c7802e079c06580e5013a096408f80670b961744355855f0ace15a429b837306de3f0406386470ff61ddc09480ef026e22f445d88b301d60e1434886dd0a6e00341b7916b07420e8c0b084f70e3904de0db85ae81d71744014836f117a22ec46388b30d960cfc1c288b701d6) (ReplayFast.packedGroup 6 0xed400b831300b5005e00c80130086012c04486090c4a1874314801700ce026a00bc1c5049a013400980ff218609d417f809102ae0b2435f89f111b6005c4734091921e242455388c88113012c0e2802900320134009800d0be2019c04d80ff1fc6013404d864f01fd019e2eb879c809700a400c804d002600341b7804b0be2019c433821b0136175c7f440678052004c2f8804d06e600341dd836f04de09ac51b8fc11eda03fc52f809b0baa175c28481e100ce226c4508883113a229c29c85ab019a3c82033ca5f06de058c5378da30a4625cc4b388bb0b5631346188c5101722fca025c019009a004c1b9836f0c4a1874314804b121e242443388c904de3f04447890b030e114c34d404b802618a430e8609008600640ab804b11b6218435f82cd0c9209ac3ff840b1151012e00983010026187431280430032012c43188ed11e609bc13586bf11160a34455404b8582010c0ab80130c3a189c00c824d06320d143ac87f7009621e443581f92241012e16083190086055c00c824d068a1d6439d80130c3a18942f5802906e60dc4137867d01361afc0bf8f271141010e00c804d0026010c04e83010622024447488d3009621c4137826b0155012e12680130096019c3678fdc80cf0134482895b01be0f243c9404b926a186c312861d00ce2552021c04d120a006400980e111a6012c30486250c3a2554021887100cf0614033404384de09ac44b88b70636010a033c95b049a151c7d180eb04ce225a025c04d120a0b04014824d002617c44b1831f068a1d6439d80670096026c07f8a37028a21c44aa81851339019e2d08599112e3c9c4aa404b805217c44b1831f049a0dcc1b786ab0b9e175c36785090a5a256c4aa80c512ad010e160824d06e60d143ac873b1e4e0a244aa81790c4a2baa00cc0a70136019c009837306e200a436786c50096039400c80e1014603bc02180db1142040c342867d0112093c5878a9b084a24fa06dc147059a0d343ac87f701b6269c324860f119903be18080128147051c00983010086097c12c88a1114e222c4418663036e0b341a480a30eaa169c32a40e18622004a062c2cd024a0382021c31f063223e200cc0130622039400983730032068c02180a701ca026c00986cf005200640d1809b06e60dc4342867d0cc218fc25180c4806b0dcc01a40e58626004a025c0130626029c04d801306e6003407280ef0b3214242af855d009503be026888f014e026c009801906221a140d48660814f013400980190d56029c07f8665062200a41898fb70be206a408080ef111d0406009804d01fe00a42f881010d7e03bc45041018026225c077c6890cc1029e0098a37014d031e026877110cd029e009861d0d560034063804680cf0134009806701de1aac01485f101fe029c7ee809c814f004c355804d005217c407f8a37014e36d412c82610372217a053c013146e013400680a7008d03be080809b002600a436780ef0231040603380130212026c0808571023319c41b983710d0a19f45608ac5149a2b740fe80212301042632180de8203004c02683110d5604040ab88c9134e1fd439c804d00260c4c34281230fca223a080c013009a0c4448288d3134e1ffc1808f9711d21e4c12f8313112d019e009868300cd03be026890f02ae256a033c09b01de019c2648ab51ced019e00986290c4a013400c890512aa0d0c18986890352019a077c0130c3a0394080804d013603fc0848905218603bc45b41098136004c3148625009a00341dd86bf121223248618f6d115a322402f8843048e169c2dc890b0a7206cc46a813921a10406026809b01fe004c48790c3118203be12c8db481cb1a0c00940e18c1a14e432340c7809a004c04d80c71fba004a06fc04d0026031e06f80fe815f18ec31e80fe8153004c050c3710459024605080898c4e0dc42478432809b0c2c0094043815e189401ac5990a21005e0bc837311b606140c0896b114218940f94013806a004c006804b009a02240238017018e15942ae896b0086019c07080b306ba38ac03b8c9c80cf394c73e84f71c19010e009800d0096031c2b280350aba21e40268089002e0ed400c81a70086394c1ae91690895010e12e826111420c0c487403580260034025804d0152022403386ab002e182c01a8091059e010c7298e7d202214dc2ae81d709ee259a054c36f0aaa0e9a021c2cf0362150402181d4812300d4009800d0096404400b8013001a012c02680891cfa394c00c855d10ea13dc3e18e0c806b0244033860b00260034025804d0112011c35583c3076a00641b8803510e2404429b85550aba191443b88750ff613743de80e106ba02cc05481a70fbe21ac248847919ca01dc77240e1801a0eec74e807f00ee3714660815900c902ce1ae84f719d601dc77540a99c5613fc03b835d193902261b785d1074d00d613082cf0122019c305804d0d56004c006804b0112031c29b85550aba155c3fd872504ba00d444b895712aa436c0c2830311a500d602686ab00ce182c06385370aae1fec3928013001a012c2ae85550ba20224167801704ae00d40d881d302f204c40548223113502a60c283050612221a01ac067009a00d445e4089859e02443198013001a011c033804d00960dbc4828257115a053c38287fb12161c940d8854103a60e9c0d8917f120224141cb83c3076a)))) (q (q (q (ReplayFast.packedGroup 6 0x34646ae80bf0216383a034c399073a048c03e8e58805f1714017807d00d20f441be8107187101a6083807d181d00be1c085c502ca05fc2c1809302ca10240188f6d044a3ffc08b906b0d3e041c0b7803b00d217141c0818107a2009c0b480cf005e08042e38c0318023a0402dc0a3016100be1e8802f18062014744402f810e009c1e8817107da0da427980b10eb6063c3b587630ed21db40e381cd050e1cbc3b786df0dee41040fa80c1005e3ccc1d7857705d63004211805a819f0f446b88bc309e608040674169976a2a6c69682051e7605a20c0cbf71a4a35a472b83d702ed05ae6068c2d17ce05ac09f417f874e3c8a0bdc3d106f905be011816482d717e46064169838a43820b2c5c902bd058e1cd8e8a82c30f74067415f820e056e8c58a8301be2e8a0acd0bb1d01055e1be8b9a82ab01bc2254153843a37aa0a8c2191745053e03d8ba2829b0f9423380aa829311d45d0814580fe0012080c07d186900e601c807d18de32c405f8c5a80730e641e8899317262e540128d8b00720d7c08040df80ee2ff205fc3d10732037a015c0bf0055050e734806f184d04fe01381cb081200c47b6822503f614a41d4837c827b04cc3f541398bca096c50985a31429023620e808c800f02ac003836c826f07846a6413587320e747574131843a2d62097ca61174629945c241238702048a094ca6914ce2e145d2412587a20f4c6084123873a2aa208fc02319c904660118cec82131a7461a4101898a2eba07fc023194103be0118c9e81d704bc1db40db81b60de204fc519013d0396263800481c3008c67940df80721dd4262835f1d01036e7f7857308ee429a069c21d12d103360118c9c819702bc02340c7992e008c70340c59992008c72d40c18c6e18e41c440b3806243ac86f40b1873e415204fc02d013d001e00383cc815f001c14240ab800e1bea054c00720f5029e0039092814b001c21a401b800e006a002c005014a01c40118c88814b027400240a39efa1e241bb409f845e15d41874005800a2f4a04ec07d1b6902465e7807d1b5d02265398bcd00ee2e5a002c091011208646ed83d5000a0fcc6e08367022604346eb8d0b01f6356c22b8573013e0ec42068f5d03190246002808901f6356c10c8113012204346f78dc506d20fcc1cc8de908ae028c1b483f30ae6429c3c3809d014a173c68b40a587e61314859409d9a2a08bc069809d0bae345a051c573013d027668a85b11a2500160028c88811302240028db100ee3212044c00501120274089808900ee36bc1cc83ed06d227fc0868d090ae6027c050c0fb1ab5027603b83e91b7902260898c8307d2323c4ff839907da0da42b9810d011100e61cc83ac800b008c089803921be089482d8117026a0fa400080911b9a37046d78ac51b8e07fc2b9836907da24f41cb84951b923d440028d5a807302742c180011bba37046d78dcf0072372c08980a0807307fc1ce80388143371c0ff80310ade0da40518d5b01423d446cd8dc91e7a0e5c24a40a3800e08a40ff856f07aa01444bd845709d6138c4098d9b02de411c0f3810d21520a1204ec3e901390286280872f0aea0da46ad8f5101460e6405040a39b8e1d2c6e440a18a021cbc3c6822903d218dc1e881bd081e2b3c25d8ad4813b0d746e6409b883a451a044c0fb0112315a048c3d307aa37e2044c09f1ab5020e0118cc08083106420d906f0081019e72b80011965017e03b8ba280b710e420a404d809a016c03e806f1b860004643405b809a36cc1c58dae809b01b403d8079195a0d74728404b80e232aa021c03d20b2100c112817b072900d64ed89d90a7a263a00cc10d18d1005e3078a4a8027185c15690fb0cf100361cc8c1c800f005c0038013030600343688048800f010c0268019000e026c033803500960bb435a8083127d012e00982a1009500d60338013001a00d2025c04300ce00640038013001a016c49f8083006b189401a8f3d0095016e0218067009a0064003809b0d6a017c176805b1289017e02682cd0086019c0148019002e004c3328f31218603042f88a251f6e022429b84d3092602840218019000e0dbc0a4809100be2a8a048c04300320ac400340898122071404480670032004c3328fb7005217c400b8a251e62032c2698043009a0b34249809d0143246c48e8cdf1089027600c800706de16da048c0670b510226009837306de16e4546826880cf005c00c80670025016e01480130c4a17c400c814500b5020e493837512d5016e49880130c4a012c2a7855f005217c4026898110fe25e4307826103622b42026c017009a004c02d862711fe0064003862512120dd447d8067801a0dbc1d3808322d5016e00b8067009a0064052890f01221574484860d0aaa242c2b4886703620b3c02d80070026192c26f87fb018e1c942d080b303a5019e048804d0032005c003801311f6019c433855f0111019e026809111f602744858019002e02944878013038a0b3c2b6803502f21d2439387ff0162019a04ec04d0032005c00380130a9e0226044890881234044026804b121200640038017002623ec044c37500cf028447f405b809a006400b80a500260dcc29b805b0c4a273a02dc537121e114c48485470c99012e0098373139d010e05480168033004c36980178032013405780170532004a00cc01700261a1c04d40178026) (ReplayFast.packedGroup 6 0x4e477e80110316068a009c013003e08742e383c1080200dc05883530b9202740148143020e040c0aa8048821f100401b80b1043a2de40a180468027171c269801f043a166c2e383c10a0e053432881790b061664087819f032a0c544ac80bf011a240c4ae89610cb6004a046d06f0cda0232087c599003e08742cd85c70782141c0a686510b9205d402a803700a6029405f8e81021e0acc0b18069852201a20b1c3c1062a056619a83da821f172410e85c71d02100401b80b1013a05d4283805502ae0a4403482b704820f6a029c895120621bc087805282af08740d1831500220bc4336906e82ab0e5c04d414d9ed203660f2828f06b203641734149a28e0bbc88d409b813614aa0a1c30522923cea0a0c2f90249014e12d8e8080131004220846909663bf4258800900a5001e5648006827311a41b5410f80220f2c48640b79d3e12f475040a98bca02fc08780a90272096c2cb86b9142d02a605484bd098a39b2054ce83098239aa051ca290986462204dc0a3151d023620080370162050400d809b20dd01a6054808d20dd00ee01d802a80ab100401b80b100aa050402a806880cb011479280b68077100403283bd0075029601b84010b7202941ca40a39306112c0518af2827f35647608c4f1c063c7209dc9df13ba1aec4e141359332266c4d78081136104be01b84010b723d9c1ca412b8802110423483950b7212da094c1291ddd004e468801312b904a6740807700fa2eba092c46b0275014e20085b900a502fe301859714721ac450640b18c823fd2056c3bd005500ee014840120b200ec2dd8c08813b37645c2402b805602260448a7300fe2bba049c3d7024902467d784bb0fb501a6237906e80a712bc1ca401f87d202440298079003e024c0344091803e309a029c09d0122014c034409d803e38ac04890cf003e01a4049809d015a433c774817108e102b62048c2d17a230a409f84f30d3e3ffc1cb8bc5022e3c8c3c78bb8813b007c74e4093804639a2048c01f00d2008c0178e5f183602442e28093003e00bc712806902e20f94055844f029a360476580231cbe081c2048fff022e3a3c1ee8f4b0f9e0e5c7918d3c8123007c0178e2500d2008c72f8c1b040e3b1c048809380f2374a048c3e108121a7c8358fff1b02362408b87cf020634f200fc3e9003d014e02990cf00621024049401f803e01a405f809081273ffc04e8f6c8123008c706401f87d204a403d812900fa024409480690126433c0118e7b0046037c1eb91350eda1bdc00f409d83b602b4058401f803e0f5c836409180d2008c04e906b01210276094809d00d201f40188023081201946d7811702060602094c069004604a403f8bfc825301a4094906b17a504a604990cf00d2008c607812f02522f642098bcc8253433c01880230812014c7ff8f6d025604d42098129188104d60858bfe825f433c097891902f630e2097c3d10046300c600839f12ca44d2094c1db08c6111c058c8f121aa0e52049c02f00d2024c0978004812702742c1809300d2008c017812901620f4409a807d08123ffc08b906b0046398c6b58b03100a07b46934135805e01a405883d100462fe42e28c210bf20df2058c023181601f4727409d80d23d440a1809d00d204d4058807f219e1a7c0118ab88163009c1e880b11efa1e2403f807b073e0f440118ec9180104d604e813500d1050e04e8069004601fc03d8bf6826b00bc097c07f004601ec5fc409d80d2053434f8023012200148678023026a0e7c04e812e826b2f6403e8ab8825f2f543e98bcc80d304d410c8069025e33640398e68826b01a409788f5025e309a015c02b174211d2067c3d9019d01a60348ddf025f01a409781350432290a09ac075025e086403480771b6904be09a812f00d2322209ac07b174604be03a806900e22f4a094c20103f62fe2025c02f009503b603a800480d3041c03440df873e39ea067c37f0f52000a059ccdb0faa3182034c06919b201a42e4814280d3042c03485c9150501a62e48069219e14ac0598919024a037c0ab8ba881672e6403b8be080d300bc7628c1d00e23342025c04b199e397a025c04b173e01dc5fc404b80fa012a01cc3ef07e63352017c069043e00e4204802f0b8a0e0401180a70062294c067406980d20e0401c85c5074e02ca067c3a701d901a60118039870200bc1f480690b9200e2034c3e9005e0e0400285c900ea052201cc02b029100be017821f007201a420480230d3e41ac0538fff170a045c5948b5b1566297458383dd03fa20140818aa080d300e40348cd8818312f4051c45100c501a6017821f0b920554017821f184e00e601785c50072042c204858301262e147ff811700ba04d434f8023043e01a403e8b0a80d3295c52481290e12040c5234039821601a42e2802f026a087c2e4852b020601f40388cb107ae0fb462d803920a625047be8cb30f1210140ac4069805e087c2e4806917f901ae345824080d301dc0974063884a0094035402f82ca041c0b784090b8a0e0434f906b00623ffc7b68117044a05fc01780631c162f9c68e8e191ac238bc0fe83dd1009018e2048fff022e41ac34f838100d205ac103806307ba058c5c640639aee3a840318d3280d339445fd8d6d1cda34a41ee8176805f0e042e2816502de05fc34f810700ba01a401780a3017f01f45f440a3818e)) (q (ReplayFast.packedGroup 6 0x5603e8002801300d4001c107002e00240018e9f181a00fc83580b71d42114400a8007007a3a9a00ac6ab002a012c6998ea5041600e201fc003132100e60558058800700243558015002e0d9c032800120d6001c0018c29185630c4228803e8007012c355906b000e00e4014809d09a60f0421780b3146a000c5ba81e70aca26ac518825d0d5a27542d08a3280071df40fe80031de22d5c7018d46809700c406a916a805f3cfc45c400380063bdc7168693005d000e0fe84bd08a2000c0548d4a802b178400385de80133a740348009000217447774009984e01a400a820b0012301200ac053002a380c037810318c10056034801500de0efc551401580d2035c00a85d1080d00560258c05002a01bc2b791951935012e025806f154501a60328c2703fa026c0008069188a0e9c791842f016608744e540698136000400380d9016634bc7c3876b0e5e08a4280806920b9026e00080070135036600080071e4640a41d39059036e2122025c037009501a67018d1c80131744004404b980a0d74025806881af172c20340d387324512068c1231839032e2608caf20d639e205fc3f307de2e9a05dc3f3173d02d61ea83ed0732221440e40598cee22e402c86f3075e1d9a059c0ab1dc902b61cf8ce8815735142128e9c8153351c6998d1d07f60d9c1ec84e2814f003461a8859177502968788bba813b00c41d28ac90a4d008673c80210b1a02048718f7d0f120f5c73b8e7f097612d204dc3970f4a16da049c075011b0004657408b80ea32ba040c0df1ca500ee01d8e5280cb0194613406b80ee33aa02ac22500a901a60378c9b09ee02cc800839702c101960378cd880bf15cc071405b89862f4a02ac5731575014e0378cda809708241058be6809301dc648404787d2301a022c107186d010607f8e10805f08a4017403f87f615d41148040807b00f4747857504521ec4302403d880600f4349803e80831de44bf403f8aea13d201dc3991cc100e635484cf01d5000e45c8f5f000500be2ba802f0a0100d603e805e805f1cc42d9401f873e016a00dc451019d005e09380e70126303200acc3100de3382003c5c5000d000e1ec8002802711a483e401187da00e2007c02507e9001e2c1802f000e083400f821f0b92001c017800f00222964581807d168500461d3893c801f17240258007a19e00a40034009880e30ca003c5c9080200dc058801f000e0f940ba85790262044c28384650156042c0154007803e00242008037001e001c0f083e90159001e00782a3056600240038037003e034c2be400f803e002401b800f03c207941f4803a801f007c0038009043a422c0b98401006e02c40a982bd07d2011c05a85c90055002600f821d000e422c2e38401006e02c40ba8103001210bc00880d9001e004c20086a10266005430384411b3d00562bc867f05de0492009c21d211605cc2008037016205d42bc8f3b057a04b401f8015011606a409e860680231f9c33481aa8013002400f8007043a040c1a985c7020e00dc20080b1003e05cc8458f3b00920e5c1e0809d0b92026a004c5c709a60022007c2930d1218c2004c0f30206171c1e0801f0b8e041c00485c9080200dc058809d025100260078009003e171c0088013008a05b418880168027064c01b840122aa200c05d801b0b7212aa008c00f0012007c2008037043a001c0ba81a9002200d4022915510060194009859f008100d600f8007043a06a4008800f080200dc058809d0b92041c0b985c700d605b400b859f014a112c371825304be27ca00bc12f017d004e2dc80be801f00242e386688013007c200803701620874003908b02e600241a9842a8013007c003821d035615e400483110b4900262cf8009003e001c06985c70782134c10e81ab0fce10042e48107028e05e42c1801712b216e419e9155072e003c00940178782134c3f3814701523a0417c813504ba09844e14009803e08740038008802704ec01a813e801f04d4217800f01a216345198a310102280a007ca0b141a28244f98547002d002601b801f080202c40b9908b0855001e20080370162007c2cd8009001e05540f0801f080200dc058857900a6001c09c80691df9003e004801f0b8e003c00981e103ca0d8c1988801043e00aa009c009001e015415982a306a20cc44008013006e15f202ac5c7001e002401b85c9204e0d8a007c59b00120154007406980a200aa02ac5c709ae0f042cc801f043a171c44f8195033e078418a8959011a2454481889504be3a02029c237014e443a007c599001d004e086802a801f007c10e859b0012171c0ba850700aa3da400785c905660f0426b803700a60294054801300d20c52009c01f043a17242e38e810782002426b8158801f166400f81750a0e0154007821d0b8e0f0426b80370b92055c02982910332032a007c28f05ce035c10f81148013007c2cd821d0b8e160c0a6801300120d4c087817d080200dc0588579028604e488d8efd025a003c01f410f86a6043a004c01f080200dc0588009028200a42cc8579080200dc05881391dfa003c0cf821d062a059c0ae803f025605220a0c21d0af22de409c8efd001e00440d1914b085e41f48a3813d8cfe0502004c01f043a05d42838401006e02c42bc8155033e07640148599001204e418a9147027a3e3414184430be9055610e857916f2) (ReplayFast.packedGroup 6 0x541df802500560044033800d002a00e40f3803b0002402c7278033072e0da402f403b8ae632a46558cb106ce0e6407140398022000c00a8025007201fc00290cd191100e600680250056004400180150072028c033803d011a0f546548e55219a114472783690076397486f84d500a900ee8668e4f06d211441f890cd007500f6063835d192900960088075003701dc031400d8226003200cc0771b310046006801500560f5401188550022006400d87d707ce009401f8367007a001407d810d014e31dc0258c64807b041c00640258fae0f9c0118855198a33546788399020e03940128c79075a0434633401b803200ac011800d002a2154008803d007e041c00284c3022604340208c9919a6317c27b801a8083043408984c3073202d401180ef0136316201fc85500460f5465e8369020e00142b980fb18e241e40868c5c807b008c42a8011198a03fc66a881d07323df43c48107000a021c2eb8cf8804b03dc0534019801a005442a809c801b303c1ae8ba300ea2f4c0158015181e30dc00c800d077e30d460e81eb02062eea006c02b002a0184607835d017e30d42288be909ee0d9c1ea800d219e30f4101803e803300ac61b8c0f06ba2e8c0158c0f06ba02fc0828bbb01ea2f1c22c803c801b00340408be8802b00ac021835d002a0064012803580fe022a012c02b00860054049801986ba041c012804100b600643eb83e7006a01d402c405b806a1f5c1f38059098603ec03a80e1023a31ea02cc05b01290106012810706ba379402081130122043402c8095821a344a048c05b0986006c03a80e080b737dc64684bb154a028202cc07518d10106012810706ba00d66ff807519ed0096083835d00821f5c1f38059004a04343eb83e7006a344403a8c64804b0fbc1cf83d5004a4444048888480b31f5c1f3810d006a0162020c10706ba010404a8113021a0fbc1cf805b09760204683807518b102561cf83d5004a44447be87891d921d840898de880b70fbc1cf8d211a22130c0404041820e093405c804100ea369202cccf100ea37d200ac04306ba056c00a804306ba00ac05f83d51232016c030840f0f0e30e4015804312320d7405f805907ed016e0218919002a0d7401580bf07aa025402d840f0f0e1d94064804306ba4444012811115d902565d3807517ad02061ea841e80df093400181448087010c1268094808700ac0548c0f022600dc1ea806f0006028c72b8daf010200e472a840f00ea1e343c28ca90f661e0482c87f10806045c07c843700860e542dd8e5c8153303c7298083013b041c076409380020222019c00300660012015c02b013a0004044807f012502760158e53012b01fc0018dc48113000c0788063800636d2019c07f1ca900ae01580330112025404e8063020e0434053c051072e0efc0728005004603ec2eb807518c6065c1d6867718fd018e04e8107021a00d602883970046029c01a807518c500d626383d520a6018c7be83ab0069029e02883a7006e201c06183970322343c01280a720a50276083809c814f03ec3b48d5b0dfe41c2028c21103c20144132804f1e920434057409b80460eb403a80fb18d9025601980a910aa0224011802b012a001404d80e5014e02ac03a8734815704347ad80750ed23d7401180b701f602aa05bc18d18c502ae42a8023016a31ca004c425001102a628680891bca00cc011802b012a027410a80a9015602dc05d808f00ea006205dcd5301f610940048d90816f131c011839f00ea03ec0868c75075a318a055c10d085e064410189d681533684053c075019902766f4809b80ea047a04ac10700650226019806f820e371403a8082806701bc011803307fe005423e90cf074a098c8aa8515187a2e8c5f4822f01f900566078103012a008c0798ba318722f1c5dd84ef002900ce04a8c0f005600cc2e6810300a60034011808906ce0f542eb8109081e1e1c3c2876521fa2efc19b80f3176100d63c4840e806700341ad8147049a00a41d3810300a610bc502803503c204dc1078f411e922a544d0803303460a4c284809b200e17dc11a409b859205e407485d9143606c435581cf1f1e0a5a01ac5230a1a014c01a4095805630d2044c3ed0175021e1ea870c8057044c015404980fe0122015c10b010e0224000802a81132f3c044807f01b9021e089810b00df008c04a4069806e00a40f08a6b1a7e1642032c3e90055018661a84bb186d01663b283d106ce13bc06d40539776109461a404b8ae641e201fc56f20121f8201ec121208900e61f983ef00cd00d62178a18804301ec010403187a612d2010cc8f000e324200ac45707b20d9c3c7837f00c21dea004c087004a115c067837f0f1e052c4f040038006394c0838015000e057c83580030052002401a809d021600c4010403580120f4400a815f20d60174001918f007600d402585d11d02032c20787870eca34ac26890fc806b002400a800702be41ac00183a71e46042c010c02117f900560af835d0006394a004ce690007042c0838003002a303a001c00302020024000800720d6005c0018029002a0f1c01a809d01362c7c018c03108060ef482c9017205100d6004906b0002001c0018015078e005c01a804b0ba200e40538c49177a034c60f40399846311c0f58bbe806b00248358001000e000c00a83c7002e17e41d38f23163d))) (q (q (ReplayFast.packedGroup 5 0x1060028b52807f0014775403d800a3b9201dc0051dcd00e60028e9c806b00146a24033800a3bb2018c0051bbd009e0028eee80430014774401f800a3b1200dc0051c5500660028cd8802f00dc426401582260032008c0051cd100366138005801a01ec00a80110046000c0024011801a01ec00d8088801b006400b801100fe008c5fe4005800a0e9400680070f49004600b80110069005e00d8016802300440a8800c803700342e98015802a006c00f802300f6000c006800700fa36fa00fc011002a003400d85830042000c0088015001a001c08c401b802a006c00f807f0046000c006800707d22f7200fc023001a001c023401b802a00440068007175a086400180491971005600a807d002a01fc00a824d002f000c00683e917a5005600a807b001a0fa400b8bfc80330fa40064017801a086401180150022053a00ac0630022008c00a8017191200340088023015a00640f08d430baa3394631914519dd006600682190022008c05689e3174603341008e8a802f0044011810b191100560118cc1002301c4008800d043e005403a807100220174006821f02b60044006821f0032005c5e9800d043e174c48c81e108e617546a18109014a00c200cc011001a087c61a8011001a087c0858bd2802f0044006821f181d004603a80710022005c00c805d00ca003200cc011002e003410c8bd2802f006c00680030432001c00c8c1717e6311c62683d1004e007c00b8c54803300cc1e8800d000608641f98919008a005c61f869306ee1e342ba822f22ad005e00685d5000500460068007002200dc1ff8017074a0e4400d8bd31be2003410c80190a2a0fcc2148062803700342e98002802f003400b8bd30432006a00bc3f3001a000c10c810b002e00cc48c810300a62fa4013837b1efa1e2420785d5021100ce00680030432303a008c00d000a000c2e98010802b00340038c3c802300340018219000e00441e88be9183a30e44468c3c80230034001821901a2001c60b8c0b013e304a006c00d00220d74035801500f60054008835d001a00cc03a8cb680670054008835d001a00cc03a8bab021a31aa019c03300220d740068039098e0eb403a89b701f631f201cc01106ba003403a8bab022633d2019c011001a0e5c1cf8ed71e2200dc7a74015801a005403881dc802b00346f78107187500460068011182a01f40068011182a01c40624011801a0044126800322c9004600680c5020e4582006c00d00f6003400a802b06ba0044644402b8016000a00ac01500fa0032012c00300990056006807b002200546d7802319050056008808300050046038800d802a00e41df806f0072) (ReplayFast.packedGroup 4 0x14dc67d83970006002c01a4007802208bc0048003006a0084003801b002e0112008c021003e00b42ba822f07361262005c23d0089002602b805d02b5001e1fe8f730e3208041ee8edd0cf6150c0fb4003808a000c01c4005801200ca001c003000e042c00281e1003600bc01e4005800a006c1ee82011ee61cbc37a8f32800b002c01f80290baa009c0858213007a00140278a951e920262002c03d011e001421782130ba6010400e8397074e0304829803700761da440386ff018633f404288730a0e004c02180970b3611b2003c0070065000600c80230022000401c401180220fa400640118022000c03c8030801300e4003c009000e00fa004c00900560114004c00d021a001c01c8009004a0024023803e80130024024400f88ae046c05e4009802a0024006803f006a006c01e84f7001d002600680090b9a0e9c0838050801300e401f8009008e0092004c0090072433c01a800d0e0e044c01e800f86fe1d8c3b48f390dfe3d7408380fb0062003c021400980120126001801100e600c2004c009007e00e4023c00b008b01b40184009808e433c0228031007e008401a8039001a13bc00480fb00850116022800c808f00f44f2800c808b100401b80b10422078411c8068801f1094007402f840200bc7b94005800a02ca021c0051b09)) (q (ReplayFast.packedGroup 1 0xf40018014800b000c0068107006203ec0038049000a0ff410c803f07be15bc004800f008500261b38038800f043401a4003800a00e402e8009000e) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27765 : (runProg 6 (evenMask 217) (s27765,get4 s27765 0) p27765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h78 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27765 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1101 21),Z5671,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1996 101),Z6977,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2942 121),Z7481,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z4314,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6134,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2353 u14 14),Z7070,(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R u94 Z3194 94),(R (R Z7672 u44 44) u108 108),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u78 Z708 78),Z4524,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u94 (R u78 Z1536 78) 94),Z6458,(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2574,Z7172,Z2574,Z2574⟩,⟨Z3432,(R Z7813 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z894,Z4728,Z894,Z894⟩,⟨Z1765,Z6658,Z1765,Z1765⟩,⟨(R u101 Z2740 101),(R Z7362 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4060,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1141 94),Z5773,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2117,Z7005,Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R Z7528 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z498 78),Z4360,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u91 Z1378 91),(R Z6204 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,Z7090,Z2404,Z2404⟩,⟨Z3257,(R (R Z7743 u98 98) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z739,Z4566,Z739,Z739⟩,⟨(R u27 Z1564 27),(R Z6534 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2618,Z7209,Z2618,Z2618⟩,⟨Z3509,Z7849,Z3509,Z3509⟩⟩,⟨⟨Z927,Z5373,Z927,Z927⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z6893 u104 104),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u120 Z2794 120),(R (R Z7404 u44 44) u108 108),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4206,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u85 85),(R Z5923 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2207,Z7023,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7551 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z560,Z4412,Z560,Z560⟩,⟨(R u27 Z1395 27),Z6304,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2443,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2443,Z2443⟩,⟨(R Z3285 u56 56),(R Z7765 u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z773,Z4614,Z773,Z773⟩,⟨Z1606,(R Z6570 u104 104),Z1606,Z1606⟩,⟨Z2656,Z7259,Z2656,Z2656⟩,Z3570⟩,⟨⟨(R u91 Z980 91),Z5436,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1897 101),Z6918,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2850,(R Z7444 u98 98),Z2850,Z2850⟩,Z3784⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4264,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1218 8),(R (R Z6074 u44 44) u108 108),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2304 101),(R Z7045 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3117 57),(R (R Z7653 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z634,Z4472,Z634,Z634⟩,⟨(R u91 Z1428 91),Z6354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),(R Z7150 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3325,Z7791,Z3325,Z3325⟩⟩,⟨⟨Z810,Z4670,Z810,Z810⟩,⟨Z1649,(R Z6618 u104 104),Z1649,Z1649⟩,⟨Z2687,(R Z7312 u104 104),Z2687,Z2687⟩,Z3620⟩,⟨⟨(R u68 Z1027 68),Z5493,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1914 37),Z6947,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7462 u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,Z5718,Z1108,Z1108⟩,⟨(R u101 Z2000 101),Z6981,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2946,Z7503,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u30 30),Z6146,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2367,(R (R Z7075 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u94 Z3202 94),Z7678,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u78 Z712 78),Z4532,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R (R Z6466 u44 44) u108 108),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨(R Z2588 u98 98),Z7190,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3441,(R (R Z7822 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z903,Z5276,Z903,Z903⟩,⟨Z1786,Z6674,Z1786,Z1786⟩,⟨Z2771,(R Z7372 u104 104),Z2771,Z2771⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4084,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1152 21),Z5780,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2140 u44 44),(R Z7010 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2979 121),Z7537,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z512,Z4372,Z512,Z512⟩,⟨(R u91 Z1382 91),Z6240,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,(R Z7108 u98 98),Z2418,Z2418⟩,⟨Z3262,(R (R Z7747 u98 98) u104 104),Z3262,Z3262⟩⟩,⟨⟨Z754,Z4582,Z754,Z754⟩,⟨(R u27 Z1571 27),(R (R Z6540 u98 98) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2632,(R Z7230 u104 104),Z2632,Z2632⟩,Z3517⟩,⟨⟨(R Z934 u66 66),Z5381,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1876 37),Z6897,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2821,Z7408,Z2821,Z2821⟩,Z3746⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4226,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1199,Z6040,Z1199,Z1199⟩,⟨(R Z2220 u108 108),Z7030,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3075 u44 44),Z7557,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4428,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),Z6316,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2451,(R Z7134 u98 98),Z2451,Z2451⟩,⟨(R u120 Z3295 120),(R Z7771 u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z783,Z4628,Z783,Z783⟩,⟨(R Z1629 u30 30),Z6584,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2663,(R Z7268 u104 104),Z2663,Z2663⟩,Z3577⟩,⟨⟨Z1000,Z5463,Z1000,Z1000⟩,⟨(R u101 Z1902 101),Z6930,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2889 120),(R Z7448 u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3799⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4276,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1232,Z6080,Z1232,Z1232⟩,⟨(R u101 Z2313 101),Z7049,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u78 Z645 78),Z4488,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u21 Z1461 21),(R Z6370 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2537,(R (R Z7154 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3339,(R (R (R Z7799 u44 44) u104 104) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z819 78),Z4682,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6630 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2692 120),(R Z7333 u98 98),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3637⟩,⟨⟨(R u68 Z1032 68),Z5507,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1941 101),(R (R Z6952 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,Z5737,Z1133,Z1133⟩,⟨(R u57 Z2067 57),(R Z6995 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),Z7507,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z475,Z4332,Z475,Z475⟩,⟨(R u94 Z1350 94),Z6162,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2376,Z7080,Z2376,Z2376⟩,⟨Z3211,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z4546,(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨(R u94 (R u78 Z1545 78) 94),Z6474,(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨(R Z2592 u98 98),Z7196,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3460,(R (R Z7827 u44 44) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z910,Z5321,Z910,Z910⟩,⟨Z1814,Z6696,Z1814,Z1814⟩,⟨(R Z2776 u56 56),(R (R Z7379 u44 44) u108 108),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4100,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1173,Z5799,Z1173,Z1173⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z7014 u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2998,(R Z7542 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z541 91),Z4388,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),(R Z6262 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2429,Z7112,Z2429,Z2429⟩,⟨Z3268,(R (R (R Z7751 u44 44) u98 98) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z759,Z4588,Z759,Z759⟩,⟨(R u91 Z1585 91),(R Z6546 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2644,(R Z7248 u98 98),Z2644,Z2644⟩,Z3525⟩,⟨⟨(R u27 Z945 27),Z5401,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6901,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R Z2829 u56 56),Z7425,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4236,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1203,Z6054,Z1203,Z1203⟩,⟨(R u37 Z2278 37),Z7034,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3100,(R (R Z7644 u98 98) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u68 Z593 68),Z4442,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1404 27),Z6326,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2477,(R (R Z7138 u44 44) u108 108),Z2477,Z2477⟩,⟨Z3302,(R (R Z7776 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨(R u8 Z794 8),Z4648,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1634 94),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2675,(R (R Z7273 u44 44) u108 108),Z2675,Z2675⟩,Z3593⟩,⟨⟨Z1011,Z5470,Z1011,Z1011⟩,⟨(R u37 Z1906 37),(R Z6938 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u120 Z2896 120),(R Z7452 u98 98),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3814⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4288,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u120 Z1242 120),Z6094,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z2322 101),(R Z7058 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,(R Z7664 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z699 78),Z4502,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1499 u85 85),Z6384,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2554,Z7158,Z2554,Z2554⟩,⟨Z3375,(R Z7803 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4690,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6640 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),Z7339,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3644⟩,⟨⟨(R u21 Z1044 21),Z5529,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1961 37),Z6956,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2933 121),(R (R Z7472 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3888,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,Z5755,Z1137,Z1137⟩,⟨(R u121 Z2102 121),(R Z7000 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2955 57),(R (R Z7523 u98 98) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z485 u14 14),Z4346,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1365 27),Z6186,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2389,Z7086,Z2389,Z2389⟩,⟨Z3237,(R Z7738 u98 98),Z3237,Z3237⟩⟩,⟨⟨Z725,Z4554,Z725,Z725⟩,⟨(R u27 Z1554 27),Z6482,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,Z7203,Z2600,Z2600⟩,⟨Z3491,Z7835,Z3491,Z3491⟩⟩,⟨⟨Z918,Z5356,Z918,Z918⟩,⟨Z1819,Z6887,Z1819,Z1819⟩,⟨(R u120 Z2790 120),Z7399,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4120,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1183,Z5850,Z1183,Z1183⟩,⟨Z2181,(R (R Z7018 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7547 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4398,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z6280,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,Z7116,Z2435,Z2435⟩,⟨Z3276,(R Z7756 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z768,Z4600,Z768,Z768⟩,⟨(R u91 Z1592 91),(R Z6558 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,(R Z7253 u98 98),Z2649,Z2649⟩,Z3564⟩,⟨⟨(R u91 Z970 91),Z5425,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1893 101),(R Z6909 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2837 120),Z7429,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4250,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,⟨(R u8 Z1209 8),Z6068,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z2291 37),Z7039,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,(R Z7648 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z608 68),Z4452,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1424 91),Z6336,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z7145 u44 44) u104 104) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3309,(R (R Z7780 u44 44) u108 108),Z3309,Z3309⟩⟩,⟨⟨(R u78 Z804 78),Z4662,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u94 Z1644 94),(R Z6610 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2682,Z7289,Z2682,Z2682⟩,Z3616⟩,⟨⟨(R u68 Z1018 68),Z5488,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1910 37),Z6942,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7457,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,Z3820⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4304,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6114,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,Z7063,Z2341,Z2341⟩,⟨(R Z3180 u30 30),(R (R Z7668 u44 44) u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4512,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨(R u94 (R u78 Z1532 78) 94),Z6394,(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨Z2561,Z7166,Z2561,Z2561⟩,⟨Z3395,(R Z7807 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z883,Z4708,Z883,Z883⟩,⟨Z1733,(R (R Z6648 u44 44) u108 108),Z1733,Z1733⟩,⟨(R u101 Z2729 101),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3661⟩,⟨⟨Z1095,Z5572,Z1095,Z1095⟩,⟨(R u37 Z1971 37),Z6973,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),Z7476,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1102 21),Z5673,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1997 101),Z6978,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2943 121),Z7482,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z4316,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6136,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2354 u14 14),(R Z7072 u98 98),(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R u94 Z3197 94),Z7673,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4526,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u94 Z1537 94),Z6460,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2580,(R Z7180 u104 104),Z2580,Z2580⟩,⟨Z3433,(R (R Z7818 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z896,Z4730,Z896,Z896⟩,⟨Z1771,Z6660,Z1771,Z1771⟩,⟨Z2753,(R (R Z7363 u44 44) u108 108),Z2753,Z2753⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4062,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u85 85),Z5774,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2126,Z7007,Z2126,Z2126⟩,⟨(R u121 Z2976 121),(R Z7530 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z501,Z4362,Z501,Z501⟩,⟨(R u91 Z1379 91),Z6222,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,Z7091,Z2406,Z2406⟩,⟨Z3258,(R (R Z7744 u98 98) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z745,Z4568,Z745,Z745⟩,⟨(R u27 Z1565 27),(R Z6536 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2626,Z7212,Z2626,Z2626⟩,Z3510⟩,⟨⟨(R Z930 u66 66),Z5376,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z6894 u44 44) u108 108),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2797,Z7405,Z2797,Z2797⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4212,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R Z1196 u85 85),Z6030,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2214,Z7024,Z2214,Z2214⟩,⟨Z3052,Z7553,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4414,Z565,Z565⟩,⟨(R u27 Z1396 27),(R Z6310 u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2444,(R Z7131 u98 98),Z2444,Z2444⟩,⟨Z3291,(R Z7767 u98 98),Z3291,Z3291⟩⟩,⟨⟨Z774,Z4616,Z774,Z774⟩,⟨Z1626,(R Z6572 u104 104),Z1626,Z1626⟩,⟨Z2657,Z7262,Z2657,Z2657⟩,Z3572⟩,⟨⟨Z985,Z5457,Z985,Z985⟩,⟨(R u101 Z1898 101),Z6920,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2858,(R (R Z7445 u98 98) u104 104),Z2858,Z2858⟩,Z3786⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4268,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1223 u56 56),(R (R Z6075 u44 44) u108 108),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2307 101),(R (R Z7046 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3118 57),Z7655,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4476,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1429 91),Z6356,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2523 121),(R Z7151 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3326,Z7792,Z3326,Z3326⟩⟩,⟨⟨Z813,Z4672,Z813,Z813⟩,⟨Z1657,(R Z6622 u104 104),Z1657,Z1657⟩,⟨Z2688,(R (R Z7313 u44 44) u108 108),Z2688,Z2688⟩,Z3632⟩,⟨⟨Z1028,Z5494,Z1028,Z1028⟩,⟨(R u37 Z1915 37),(R Z6949 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 Z2918 57),(R Z7464 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,Z5732,Z1111,Z1111⟩,⟨(R u8 Z2026 8),(R Z6992 u98 98),(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u57 Z2947 57),(R Z7504 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4324,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1330 u30 30),Z6154,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u78 Z2368 78),Z7076,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u94 Z3203 94),Z7680,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z4536,(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R (R Z6468 u44 44) u108 108),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2589,Z7193,Z2589,Z2589⟩,⟨Z3446,(R (R Z7824 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z904,Z5313,Z904,Z904⟩,⟨Z1787,Z6676,Z1787,Z1787⟩,⟨Z2772,(R Z7373 u104 104),Z2772,Z2772⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,Z5782,Z1155,Z1155⟩,⟨(R Z2141 u44 44),(R Z7011 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4376,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z6246,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2420,Z7109,Z2420,Z2420⟩,⟨Z3264,(R (R (R Z7748 u44 44) u98 98) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z755,Z4584,Z755,Z755⟩,⟨(R u27 Z1572 27),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,(R (R Z7231 u44 44) u108 108),Z2639,Z2639⟩,Z3519⟩,⟨⟨(R Z935 u66 66),Z5383,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1879 37),Z6898,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,Z7409,Z2824,Z2824⟩,Z3749⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4228,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R Z1200 u85 85),Z6042,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2221 u108 108),Z7031,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3076 u44 44),Z7558,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4432,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1400 27),(R Z6318 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2455,(R Z7135 u98 98),Z2455,Z2455⟩,⟨(R u120 Z3298 120),(R Z7772 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z784,Z4632,Z784,Z784⟩,⟨(R Z1630 u30 30),Z6586,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2667,(R Z7270 u104 104),Z2667,Z2667⟩,Z3578⟩,⟨⟨Z1002,Z5464,Z1002,Z1002⟩,⟨(R u101 Z1903 101),Z6932,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2890 120),(R Z7449 u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3810⟩⟩,⟨⟨⟨Z352,Z4280,Z352,Z352⟩,⟨(R u120 Z1234 120),Z6082,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z2316 101),Z7050,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),(R Z7661 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u78 Z647 78),Z4490,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u21 Z1467 21),(R (R Z6376 u44 44) u108 108),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2541,(R (R Z7155 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3341,(R (R (R Z7800 u44 44) u104 104) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z822,Z4684,Z822,Z822⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6632 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2693,Z7334,Z2693,Z2693⟩,Z3639⟩,⟨⟨(R u68 Z1034 68),Z5508,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1958,Z6953,Z1958,Z1958⟩,⟨(R u121 Z2930 121),(R (R Z7469 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,Z5750,Z1134,Z1134⟩,⟨(R u57 Z2070 57),(R Z6997 u98 98),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2951 57),Z7509,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z480 u14 14),Z4336,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u94 Z1351 94),Z6174,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2382,Z7081,Z2382,Z2382⟩,⟨Z3219,(R Z7735 u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z4548,(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨(R u94 (R u78 Z1546 78) 94),Z6476,(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨(R Z2593 u98 98),Z7198,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3463,(R (R Z7830 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z911,Z5333,Z911,Z911⟩,⟨Z1815,Z6884,Z1815,Z1815⟩,⟨(R Z2777 u56 56),(R (R Z7380 u44 44) u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4104,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1180,Z5800,Z1180,Z1180⟩,⟨(R Z2168 u98 98),(R Z7015 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7543 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4392,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R Z6264 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2430,Z7113,Z2430,Z2430⟩,⟨Z3270,(R (R (R Z7752 u44 44) u98 98) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z760,Z4592,Z760,Z760⟩,⟨(R u91 Z1586 91),(R Z6550 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2645,(R (R Z7249 u98 98) u104 104),Z2645,Z2645⟩,Z3539⟩,⟨⟨(R u27 Z954 27),Z5415,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z6902,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2830 u56 56),(R Z7426 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4244,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u8 Z1204 8),Z6056,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z2281 37),Z7035,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3101 u108 108),(R (R (R Z7645 u44 44) u98 98) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u68 Z596 68),Z4444,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1421 91),Z6328,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7139,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u120 Z3304 120),(R (R Z7777 u44 44) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u8 Z795 8),Z4650,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1635 94),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u120 Z2678 120),(R (R Z7274 u44 44) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3613⟩,⟨⟨(R Z1013 u4 4),Z5472,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1907 37),(R (R Z6939 u44 44) u108 108),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u120 Z2898 120),(R Z7453 u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4290,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u120 Z1245 120),Z6096,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2329,Z7059,Z2329,Z2329⟩,⟨Z3160,(R Z7665 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4504,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨(R u94 Z1527 94),Z6386,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2557,Z7159,Z2557,Z2557⟩,⟨Z3376,(R Z7804 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z859 65),Z4692,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6641 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7340,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3645⟩,⟨⟨(R u21 Z1051 21),Z5535,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1962 37),Z6957,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2934 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3947,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u94 Z1138 94),Z5756,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u121 Z2106 121),(R Z7001 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2956 57),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z486 78),Z4348,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u27 Z1372 27),Z6188,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2392,(R Z7087 u104 104),Z2392,Z2392⟩,⟨Z3245,(R Z7740 u98 98),Z3245,Z3245⟩⟩,⟨⟨Z726,Z4556,Z726,Z726⟩,⟨(R u27 Z1558 27),Z6484,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2606,(R Z7205 u98 98),Z2606,Z2606⟩,⟨Z3495,Z7837,Z3495,Z3495⟩⟩,⟨⟨Z920,Z5366,Z920,Z920⟩,⟨Z1821,Z6889,Z1821,Z1821⟩,⟨(R u120 Z2791 120),(R Z7401 u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4192,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,Z5851,Z1184,Z1184⟩,⟨(R Z2193 u44 44),(R (R Z7019 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7548 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4400,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z6282,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,Z7117,Z2437,Z2437⟩,⟨Z3277,(R Z7758 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z770,Z4604,Z770,Z770⟩,⟨(R u91 Z1596 91),(R Z6562 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2650,(R Z7256 u98 98),Z2650,Z2650⟩,Z3566⟩,⟨⟨(R u91 Z971 91),Z5428,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),(R (R Z6910 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2839 120),Z7430,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4252,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1212,(R Z6070 u104 104),Z1212,Z1212⟩,⟨(R u37 Z2294 37),Z7041,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3106 57),(R Z7649 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4460,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1425 91),Z6338,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7146 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u120 Z3310 120),(R (R Z7781 u44 44) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u78 Z806 78),Z4664,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u94 Z1646 94),(R Z6612 u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u120 Z2684 120),(R (R Z7300 u44 44) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3617⟩,⟨⟨(R u68 Z1021 68),Z5489,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1911 37),Z6943,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7458,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4306,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6121,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2343,Z7064,Z2343,Z2343⟩,⟨(R Z3181 u30 30),(R (R Z7669 u44 44) u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4516,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u94 Z1533 94),Z6396,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2562,Z7167,Z2562,Z2562⟩,⟨Z3412,(R Z7808 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z885,Z4722,Z885,Z885⟩,⟨Z1734,(R (R Z6652 u44 44) u108 108),Z1734,Z1734⟩,⟨(R u101 Z2732 101),(R Z7356 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3663⟩,⟨⟨(R u21 Z1096 21),Z5575,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1972 37),(R Z6974 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),Z7477,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1105 21),Z5708,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1998 101),Z6979,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2944 121),Z7486,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z406,Z4318,Z406,Z406⟩,⟨Z1307,(R Z6138 u104 104),Z1307,Z1307⟩,⟨(R Z2355 u14 14),Z7073,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R u94 Z3199 94),Z7674,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u78 Z710 78),Z4528,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u94 (R u78 Z1538 78) 94),(R Z6462 u104 104),(R u94 (R u78 Z1538 78) 94),(R u94 (R u78 Z1538 78) 94)⟩,⟨Z2582,(R (R Z7181 u44 44) u108 108),Z2582,Z2582⟩,⟨Z3434,(R (R Z7820 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z898,Z4732,Z898,Z898⟩,⟨Z1773,Z6662,Z1773,Z1773⟩,⟨Z2758,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2758,Z2758⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5776,Z1148,Z1148⟩,⟨Z2135,Z7008,Z2135,Z2135⟩,⟨(R u121 Z2977 121),(R Z7531 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z504 78),Z4364,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u91 Z1380 91),Z6234,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,Z7092,Z2414,Z2414⟩,⟨Z3259,(R (R Z7745 u98 98) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z749,Z4572,Z749,Z749⟩,⟨(R u27 Z1566 27),(R (R Z6537 u98 98) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2627,(R Z7228 u98 98),Z2627,Z2627⟩,Z3512⟩,⟨⟨(R Z932 u66 66),Z5377,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u68 Z1854 68),Z6895,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2804,Z7406,Z2804,Z2804⟩,Z3742⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4216,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1197 u85 85),Z6034,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2217 u108 108),Z7027,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3073 u44 44),Z7554,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z586 u4 4),Z4416,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1397 27),(R Z6312 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2449,(R Z7132 u98 98),Z2449,Z2449⟩,⟨(R u120 Z3292 120),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z775,Z4620,Z775,Z775⟩,⟨(R Z1627 u30 30),(R (R Z6574 u44 44) u108 108),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2661,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2661,Z2661⟩,Z3574⟩,⟨⟨Z989,Z5461,Z989,Z989⟩,⟨(R u101 Z1899 101),(R Z6924 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2886 120),(R (R (R Z7446 u44 44) u98 98) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3789⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4271,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1228,(R (R Z6076 u44 44) u108 108),Z1228,Z1228⟩,⟨(R u101 Z2310 101),Z7047,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3132 121),Z7656,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4480,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u91 Z1430 91),(R Z6362 u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2525 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3327,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z815 78),Z4674,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1659,(R Z6626 u104 104),Z1659,Z1659⟩,⟨(R u120 Z2690 120),Z7317,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3633⟩,⟨⟨(R u68 Z1029 68),Z5496,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1939 101),Z6950,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2924 57),(R Z7466 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5735,Z1114,Z1114⟩,⟨(R u8 Z2029 8),(R (R Z6993 u98 98) u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u57 Z2948 57),(R (R Z7505 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z455,Z4326,Z455,Z455⟩,⟨Z1331,Z6156,Z1331,Z1331⟩,⟨(R u78 Z2371 78),Z7078,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u94 Z3204 94),Z7683,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4542,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u94 (R u78 Z1543 78) 94),Z6470,(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨(R Z2590 u98 98),(R Z7194 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3447,(R (R Z7825 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z906,Z5317,Z906,Z906⟩,⟨Z1788,Z6680,Z1788,Z1788⟩,⟨(R Z2774 u56 56),(R (R Z7377 u44 44) u108 108),(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4096,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,Z5787,Z1158,Z1158⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7012 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),(R Z7540 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4380,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z6248,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2421,(R Z7110 u104 104),Z2421,Z2421⟩,⟨Z3265,(R (R (R Z7749 u44 44) u98 98) u108 108),Z3265,Z3265⟩⟩,⟨⟨Z757,Z4586,Z757,Z757⟩,⟨(R u91 Z1580 91),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2641,Z7234,Z2641,Z2641⟩,Z3521⟩,⟨⟨Z936,Z5384,Z936,Z936⟩,⟨(R u37 Z1880 37),Z6899,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2826,Z7410,Z2826,Z2826⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4230,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1201,Z6044,Z1201,Z1201⟩,⟨Z2222,Z7032,Z2222,Z2222⟩,⟨(R Z3077 u44 44),Z7562,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4436,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1401 27),(R (R Z6324 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2458 u44 44),(R Z7136 u98 98),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u120 Z3299 120),(R Z7773 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u8 Z785 8),Z4640,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1631,Z6588,Z1631,Z1631⟩,⟨(R Z2670 u56 56),(R Z7271 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3579⟩,⟨⟨Z1004,Z5467,Z1004,Z1004⟩,⟨(R u101 Z1904 101),Z6934,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2892 120),(R Z7450 u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4284,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u120 Z1236 120),Z6086,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z2317 101),Z7054,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),(R Z7662 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z670,Z4492,Z670,Z670⟩,⟨(R Z1470 u30 30),Z6378,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2548,(R (R Z7156 u44 44) u108 108),Z2548,Z2548⟩,⟨Z3372,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z828 u72 72),Z4686,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6636 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2697,(R Z7335 u104 104),Z2697,Z2697⟩,Z3641⟩,⟨⟨(R u68 Z1035 68),Z5515,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1959 37),Z6954,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),(R (R Z7470 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1135 94),Z5751,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2086,(R Z6998 u98 98),Z2086,Z2086⟩,⟨(R u57 Z2952 57),Z7510,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z481 u14 14),Z4342,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1357,Z6176,Z1357,Z1357⟩,⟨Z2385,Z7083,Z2385,Z2385⟩,⟨Z3233,(R Z7736 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u78 Z719 78),Z4550,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u94 Z1548 94),Z6478,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2594,Z7200,Z2594,Z2594⟩,⟨Z3465,(R (R Z7831 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z913,Z5338,Z913,Z913⟩,⟨Z1817,Z6885,Z1817,Z1817⟩,⟨(R Z2779 u56 56),(R (R Z7381 u44 44) u108 108),(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4112,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,Z5801,Z1181,Z1181⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7016 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7544 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4394,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),Z6274,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2432,Z7114,Z2432,Z2432⟩,⟨Z3271,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z761,Z4596,Z761,Z761⟩,⟨(R u91 Z1590 91),(R Z6554 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R (R (R Z7250 u44 44) u98 98) u108 108),Z2646,Z2646⟩,Z3545⟩,⟨⟨(R u91 Z964 91),Z5417,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),Z6905,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2834 120),(R (R Z7427 u44 44) u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4246,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1206,(R Z6062 u98 98),Z1206,Z1206⟩,⟨(R u37 Z2284 37),Z7036,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3102 u108 108),(R Z7646 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u68 Z602 68),Z4446,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1422 91),Z6329,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2484 u108 108),Z7140,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u120 Z3307 120),(R (R Z7778 u44 44) u108 108),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z796,Z4652,Z796,Z796⟩,⟨Z1640,(R Z6606 u104 104),Z1640,Z1640⟩,⟨(R u120 Z2679 120),(R (R Z7275 u44 44) u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3614⟩,⟨⟨(R Z1014 u4 4),Z5474,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1908 37),Z6940,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u120 Z2900 120),(R (R Z7454 u44 44) u108 108),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4292,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1248 u72 72),Z6102,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2330,(R (R Z7061 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3169,(R Z7666 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u78 Z701 78),Z4506,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u94 Z1528 94),Z6388,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2558,Z7160,Z2558,Z2558⟩,⟨Z3378,(R Z7805 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z866 65),Z4700,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R (R Z6642 u44 44) u108 108),Z1726,Z1726⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7353 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3649⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5550,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z6958,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),Z7474,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3951,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1139 94),Z5760,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u121 Z2109 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2973 121),(R Z7525 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z495,Z4352,Z495,Z495⟩,⟨(R u27 Z1374 27),(R Z6194 u98 98),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2394,(R (R Z7088 u44 44) u108 108),Z2394,Z2394⟩,⟨Z3246,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z728,Z4560,Z728,Z728⟩,⟨(R u27 Z1559 27),Z6486,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2615,(R Z7207 u104 104),Z2615,Z2615⟩,⟨Z3496,Z7839,Z3496,Z3496⟩⟩,⟨⟨Z922,Z5370,Z922,Z922⟩,⟨Z1824,(R Z6891 u98 98),Z1824,Z1824⟩,⟨(R u120 Z2792 120),Z7402,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4196,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5852,Z1193,Z1193⟩,⟨(R Z2194 u44 44),(R (R Z7020 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7549 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4404,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z6294,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,(R Z7128 u98 98),Z2438,Z2438⟩,⟨Z3280,(R Z7759 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z771,Z4610,Z771,Z771⟩,⟨(R u91 Z1597 91),(R Z6564 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2651,(R Z7257 u104 104),Z2651,Z2651⟩,Z3568⟩,⟨⟨(R u91 Z973 91),Z5429,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),Z6912,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2840 120),Z7431,(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3780⟩⟩,⟨⟨⟨Z300,Z4256,Z300,Z300⟩,⟨(R u8 Z1213 8),(R Z6072 u104 104),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z2296 37),(R Z7043 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3110 57),(R Z7650 u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R u91 Z1426 91),Z6340,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),(R Z7148 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3313,Z7787,Z3313,Z3313⟩⟩,⟨⟨(R u78 Z807 78),Z4666,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u94 Z1647 94),(R Z6614 u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u120 Z2685 120),Z7308,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3618⟩,⟨⟨(R u68 Z1025 68),Z5491,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1912 37),Z6944,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z7459,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩,Z3822⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4308,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6122,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2350,Z7065,Z2350,Z2350⟩,⟨(R u94 Z3188 94),(R (R Z7670 u44 44) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u78 Z706 78),Z4518,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R Z6454 u98 98),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2563,Z7168,Z2563,Z2563⟩,⟨Z3415,(R Z7810 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z887,Z4724,Z887,Z887⟩,⟨Z1735,Z6654,Z1735,Z1735⟩,⟨(R u101 Z2734 101),(R Z7358 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3665⟩,⟨⟨(R u21 Z1098 21),Z5616,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1974 37),(R (R Z6975 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z7478,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1107,Z5716,Z1107,Z1107⟩,⟨(R u101 Z1999 101),Z6980,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2945 121),(R Z7502 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4320,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1327,(R (R Z6142 u44 44) u108 108),Z1327,Z1327⟩,⟨Z2366,(R Z7074 u104 104),Z2366,Z2366⟩,⟨(R u94 Z3200 94),Z7675,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4530,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u94 Z1539 94),(R Z6464 u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2585,Z7188,Z2585,Z2585⟩,⟨Z3437,(R (R Z7821 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z901,Z5020,Z901,Z901⟩,⟨Z1775,Z6664,Z1775,Z1775⟩,⟨Z2770,(R Z7371 u104 104),Z2770,Z2770⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1151 21),Z5778,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2138 u44 44),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2978 121),Z7535,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z509 u66 66),Z4368,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1381 91),Z6238,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2415,Z7094,Z2415,Z2415⟩,⟨Z3260,(R (R Z7746 u98 98) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z752,Z4580,Z752,Z752⟩,⟨(R u27 Z1570 27),(R (R Z6538 u98 98) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2630,Z7229,Z2630,Z2630⟩,Z3515⟩,⟨⟨(R Z933 u66 66),Z5379,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6896,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2806,Z7407,Z2806,Z2806⟩,Z3743⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4220,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1198 u85 85),Z6036,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2219 u108 108),Z7029,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3074,Z7555,Z3074,Z3074⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4420,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1398 27),Z6314,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2450,(R Z7133 u98 98),Z2450,Z2450⟩,⟨Z3293,(R Z7770 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z777,Z4624,Z777,Z777⟩,⟨(R Z1628 u30 30),Z6582,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2662,(R Z7267 u104 104),Z2662,Z2662⟩,Z3575⟩,⟨⟨Z993,Z5462,Z993,Z993⟩,⟨(R u101 Z1901 101),(R (R Z6925 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2887 120),(R Z7447 u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3792⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4272,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u120 Z1231 120),Z6078,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z2311 101),Z7048,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),Z7657,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4486,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1446,(R Z6364 u98 98),Z1446,Z1446⟩,⟨(R u121 Z2529 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3337,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z816 78),Z4676,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6629 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2691 120),Z7318,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3635⟩,⟨⟨(R u68 Z1031 68),Z5506,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1940 101),(R Z6951 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2928 57),(R Z7467 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1132 94),Z5736,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2032 u56 56),(R (R (R Z6994 u44 44) u98 98) u108 108),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u57 Z2949 57),Z7506,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z459,Z4328,Z459,Z459⟩,⟨(R u94 Z1344 94),Z6158,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u78 Z2374 78),Z7079,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3205,(R (R Z7733 u98 98) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z715 78),Z4544,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u94 Z1544 94),Z6472,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2591 u98 98),(R (R Z7195 u44 44) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3449,(R (R Z7826 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨Z908,Z5320,Z908,Z908⟩,⟨Z1813,Z6694,Z1813,Z1813⟩,⟨(R Z2775 u56 56),(R (R Z7378 u44 44) u108 108),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4098,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1164 21),Z5788,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7013 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),(R Z7541 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4384,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R Z6254 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,(R (R Z7111 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3267,(R (R (R Z7750 u44 44) u98 98) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z758,Z4587,Z758,Z758⟩,⟨(R u91 Z1584 91),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,Z7235,Z2642,Z2642⟩,Z3524⟩,⟨⟨(R u27 Z941 27),Z5400,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z6900,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2827 u56 56),(R Z7424 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3752⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4232,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1202,Z6046,Z1202,Z1202⟩,⟨Z2276,Z7033,Z2276,Z2276⟩,⟨(R Z3099 u108 108),(R Z7643 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4440,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1403 27),Z6325,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2471,(R Z7137 u104 104),Z2471,Z2471⟩,⟨(R u120 Z3301 120),(R Z7774 u104 104),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z787,Z4644,Z787,Z787⟩,⟨(R Z1632 u30 30),Z6592,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u120 Z2674 120),(R (R Z7272 u44 44) u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3589⟩,⟨⟨(R Z1010 u4 4),Z5468,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1905,(R Z6936 u98 98),Z1905,Z1905⟩,⟨(R u120 Z2894 120),(R Z7451 u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4286,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u120 Z1240 120),Z6090,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z2320 101),Z7056,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3155,(R Z7663 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u78 Z698 78),Z4496,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u94 Z1477 94),Z6382,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2553,(R (R Z7157 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3373,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z830,Z4688,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6638 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z7336 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩,⟨⟨Z1037,Z5526,Z1037,Z1037⟩,⟨(R u37 Z1960 37),Z6955,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2932 121),(R (R Z7471 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1136 94),Z5752,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u121 Z2093 121),(R Z6999 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),(R Z7522 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z483,Z4344,Z483,Z483⟩,⟨(R u27 Z1363 27),Z6178,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2388,(R Z7085 u98 98),Z2388,Z2388⟩,⟨Z3234,(R Z7737 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨Z1553,Z6480,Z1553,Z1553⟩,⟨Z2598,Z7201,Z2598,Z2598⟩,⟨Z3488,Z7833,Z3488,Z3488⟩⟩,⟨⟨Z916,Z5339,Z916,Z916⟩,⟨Z1818,Z6886,Z1818,Z1818⟩,⟨(R u120 Z2780 120),Z7388,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4116,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,Z5829,Z1182,Z1182⟩,⟨Z2170,(R (R Z7017 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7546 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4396,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z6278,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,Z7115,Z2434,Z2434⟩,⟨Z3274,(R Z7755 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z765,Z4598,Z765,Z765⟩,⟨(R u91 Z1591 91),(R Z6556 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,(R Z7251 u98 98),Z2647,Z2647⟩,Z3563⟩,⟨⟨(R u91 Z967 91),Z5424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),(R Z6907 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2836 120),Z7428,(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4248,Z247,Z247⟩,⟨(R u8 Z1207 8),(R Z6064 u98 98),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z2285 37),Z7038,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3103 u108 108),(R Z7647 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u68 Z605 68),Z4448,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1423 91),Z6334,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2485 u104 104),Z7144,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u120 Z3308 120),(R (R Z7779 u44 44) u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u8 Z797 8),Z4656,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1643 94),(R Z6608 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u120 Z2680 120),(R (R Z7276 u44 44) u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3615⟩,⟨⟨(R Z1015 u4 4),Z5475,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1909 37),Z6941,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u120 Z2903 120),Z7455,(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4296,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1254,Z6110,Z1254,Z1254⟩,⟨Z2335,Z7062,Z2335,Z2335⟩,⟨Z3172,(R (R Z7667 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u78 Z702 78),Z4508,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u94 (R u78 Z1529 78) 94),Z6390,(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨Z2560,Z7163,Z2560,Z2560⟩,⟨Z3380,(R Z7806 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z878 u85 85),Z4704,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1729,(R (R Z6644 u44 44) u108 108),Z1729,Z1729⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7354 u98 98) u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3656⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5553,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1970 37),(R Z6972 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),Z7475,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5767,Z1140,Z1140⟩,⟨Z2112,Z7004,Z2112,Z2112⟩,⟨(R u121 Z2974 121),(R Z7527 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z497 78),Z4358,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u27 Z1377 27),(R Z6202 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,Z7089,Z2401,Z2401⟩,⟨Z3251,(R (R Z7742 u98 98) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z733,Z4564,Z733,Z733⟩,⟨(R u27 Z1560 27),Z6488,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,(R (R Z7208 u44 44) u108 108),Z2616,Z2616⟩,⟨Z3508,Z7843,Z3508,Z3508⟩⟩,⟨⟨Z924,Z5372,Z924,Z924⟩,⟨Z1830,Z6892,Z1830,Z1830⟩,⟨(R u120 Z2793 120),(R Z7403 u104 104),(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4200,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,Z5907,Z1194,Z1194⟩,⟨(R Z2195 u44 44),(R (R Z7021 u44 44) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7550 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4410,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,Z6302,Z1394,Z1394⟩,⟨Z2439,(R (R Z7129 u98 98) u104 104),Z2439,Z2439⟩,⟨Z3283,(R Z7764 u98 98),Z3283,Z3283⟩⟩,⟨⟨Z772,Z4612,Z772,Z772⟩,⟨(R u91 Z1598 91),(R Z6566 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2655,(R (R Z7258 u44 44) u108 108),Z2655,Z2655⟩,Z3569⟩,⟨⟨(R u91 Z977 91),Z5430,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z6915,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2841 120),Z7432,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4260,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1215 8),(R (R Z6073 u44 44) u108 108),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2299,Z7044,Z2299,Z2299⟩,⟨(R u57 Z3112 57),(R Z7652 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z630,Z4468,Z630,Z630⟩,⟨(R u91 Z1427 91),Z6346,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2493 57),(R Z7149 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3317,Z7789,Z3317,Z3317⟩⟩,⟨⟨Z809,Z4668,Z809,Z809⟩,⟨(R u94 Z1648 94),(R Z6616 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u120 Z2686 120),(R Z7310 u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3619⟩,⟨⟨Z1026,Z5492,Z1026,Z1026⟩,⟨(R u37 Z1913 37),Z6945,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4312,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6130 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2351 u14 14),Z7067,(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨(R u94 Z3193 94),(R (R Z7671 u44 44) u108 108),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u94 (R u78 Z707 78) 94),Z4520,(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,⟨(R u94 Z1535 94),(R Z6456 u98 98),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2565,Z7169,Z2565,Z2565⟩,⟨Z3417,(R Z7812 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z892,Z4726,Z892,Z892⟩,⟨Z1737,Z6656,Z1737,Z1737⟩,⟨(R u101 Z2738 101),(R Z7361 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3666⟩,⟨⟨(R u21 Z1099 21),Z5619,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1995 101),Z6976,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2941 121),Z7479,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27765 ok27765)
